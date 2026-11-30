"""Exhaust exponent boxes for specified smallest prime bases of odd numbers."""
import argparse
import bisect
import collections
import json
import math
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=150000)
def prime(p):
    return p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))


def next_primes(start,count):
    found=[]
    p=start if start%2 else start+1
    while len(found)<count:
        if prime(p): found.append(p)
        p+=2
    return found


@lru_cache(maxsize=None)
def factor(p,a):
    power=p**a
    return Fraction((power*p-1)//(p-1),power)


def divisors(ps,exps):
    result=[1]
    for p,a in zip(ps,exps):
        result=[d*p**i for i in range(a+1) for d in result]
    return sorted(result)


def divisors_through(ps,exps,target):
    result=[1]
    for p,a in zip(ps,exps):
        prior=result
        result=prior[:]
        power=1
        for _ in range(a):
            power*=p
            if power>target: break
            bound=target//power
            result.extend(d*power for d in prior if d<=bound)
    return sorted(result)


def subset(target,ds):
    """Return an explicit subset, or None after an exhaustive interval DP."""
    ds=[d for d in ds if d<=target]
    if target==0: return []
    if not ds or sum(ds)<target: return None
    ds.sort()
    # Small divisors form an exact reserve for the last part of a greedy sum.
    small=[d for d in ds if d<=2000]
    mask=1
    history=[]
    for d in small:
        history.append(mask)
        mask|=mask<<d
    reserve=mask.bit_length()-1
    def finish(t):
        taken=[]
        for d,old in zip(reversed(small),reversed(history)):
            if not (old>>t)&1:
                taken.append(d)
                t-=d
        assert t==0
        return taken
    for keep in (0,reserve//4,reserve//2):
        t=target
        chosen=[]
        for d in reversed(ds[len(small):]):
            if t<=reserve and (mask>>t)&1: break
            if d<=t-keep: chosen.append(d); t-=d
        if 0<=t<=reserve and (mask>>t)&1:
            return chosen+finish(t)
    # Merge the old attainable intervals with their translates. Reconstruct
    # a witness backwards so every abundant leaf has a direct integer check.
    intervals=[(0,0)]
    stages=[]
    for d in ds:
        stages.append(intervals)
        shifted=[(l+d,min(h+d,target)) for l,h in intervals if l+d<=target]
        merged=[]
        for l,h in sorted(intervals+shifted):
            if merged and l<=merged[-1][1]+1:
                merged[-1]=(merged[-1][0],max(merged[-1][1],h))
            else: merged.append((l,h))
        intervals=merged
        if merged[-1][1]==target: break
    if intervals[-1][1]!=target: return None
    t=target
    chosen=[]
    for idx in range(len(stages)-1,-1,-1):
        old=stages[idx]
        j=bisect.bisect_right(old,(t,t+target+1))-1
        if j<0 or old[j][1]<t:
            d=ds[idx]
            chosen.append(d); t-=d
    assert t==0
    return chosen


def proper_middle(ds):
    """Certify an interval [L,sum(ds)-L] using every proper divisor once."""
    mask=1
    total=0
    for i,d in enumerate(ds):
        if total+d>2000000: return None
        mask|=mask<<d
        total+=d
        if i<10: continue
        holes=(~mask)&((1<<(total//2+1))-1)
        low=holes.bit_length()
        if 2*low>total: continue
        # Both endpoints and every integer between are subset sums, by
        # symmetry around half the sum. Translates must overlap or touch.
        length=total-2*low+1
        for other in ds[i+1:]:
            if other>length: break
            length+=other
        else:
            return low
    return None


def remove_band(intervals,low,high):
    result=[]
    for a,b in intervals:
        if low>b or high<a or low>high: result.append((a,b)); continue
        if a<low: result.append((a,low-1))
        if b>high: result.append((high+1,b))
    return result


def check_middle(ds,low):
    # Independent full interval-set computation, including every divisor.
    # Monotone lists are merged in order; no "dense reserve" hypothesis.
    intervals=[(0,0)]
    for d in ds:
        new=[]
        for l,h in sorted(intervals+[(l+d,h+d) for l,h in intervals]):
            if new and l<=new[-1][1]+1:
                new[-1]=(new[-1][0],max(new[-1][1],h))
            else:
                new.append((l,h))
        intervals=new
    end=sum(ds)-low
    assert any(l<=low and h>=end for l,h in intervals)


@lru_cache(maxsize=2048)
def prefix_data(ps,exps):
    # For small bases the full set can give a much tighter band. For
    # example 3,7,13,19 gives margin 19 where inheritance alone gives 136.
    inexpensive=(len(ps)<=4 and ps[-1]<=100 and math.prod(a+1 for a in exps)<=2500)
    if len(ps)>=2 and not inexpensive:
        parent,total,h=prefix_data(ps[:-1],exps[:-1])
        p,a=ps[-1],exps[-1]
        if h is not None and total:
            low,high=inheritance_range(parent,total,h)
            if low<=p<=high:
                power=p**a
                m=parent*power
                new_total=(parent+total)*((power*p-1)//(p-1))-m
                return m,new_total,h
    ds=divisors(ps,exps)
    m=ds.pop()
    return m,sum(ds),proper_middle(ds)


def inheritance_range(m,total,h):
    # At every exponent a>=1 the proper divisors of m*p^a split into
    # divisors of m and p times the proper divisors of m*p^(a-1).
    # In the second group's unscaled sums use 0, the central band, and
    # the total. Their maximum consecutive gap is max(1,h). Translates
    # of the first group's band overlap. Adding m in that first group
    # extends the resulting band through the entire new total minus h.
    width=total-2*h+1
    return (max(2,(m-width+total-1)//total),width//max(1,h))


@lru_cache(maxsize=4096)
def excludes_extensions(ps,exps,count):
    """Rule out weird multiples with at most count coprime new prime bases."""
    m,total,h=prefix_data(ps,exps)
    if h is None or total>=m or h>m:
        return False
    common=math.gcd(2*m,m+total)
    gap=max(1,h)
    # At any prefix m*u with a weird completion, the deficiency is a
    # positive multiple of common. Its least remaining base q satisfies
    # q*common < 2*count*m*u. Proper divisor totals grow at least by u.
    if common*(total-2*h)<2*count*m*gap or m+2*h>3*total:
        return False
    if common>=h:
        return True
    # Every old proper divisor remains available. Check if all the small
    # positive excesses divisible by common already have representations.
    bits=1
    mask=(1<<h)-1
    for d in divisors_through(ps,exps,h-1):
        bits=(bits|(bits<<d))&mask
    return all((bits>>e)&1 for e in range(common,h,common))


def explore(k,initial,next_min,cap,cover,audit,pending,resume):
    stats=collections.Counter()
    max_n=max_last=0
    undecided=[]
    def certify(ps,exps,n,sigma):
        nonlocal max_n
        excess=sigma-2*n
        assert excess>=0
        used_band=False
        if cover and not audit and len(ps)>=2:
            # All divisors of this smaller prefix are proper divisors of n.
            m,total,h=prefix_data(ps[:-1],exps[:-1])
            if h is not None and total:
                a,b=inheritance_range(m,total,h)
                if a<=ps[-1]<=b and h<=min(n,excess):
                    used_band=True
                    stats['inherited_leaves']+=1
                else:
                    used_band=(h<=excess<=total-h or m+h<=excess<=m+total-h)
        if used_band:
            stats['leaf_bands']+=1
        else:
            if audit:
                ds=divisors(ps,exps)
                assert ds.pop()==n and sum(ds)==sigma-n
            else:
                ds=divisors_through(ps,exps,min(excess,n-1))
            witness=subset(excess,ds)
            if witness is None:
                print('EXACT WEIRD CANDIDATE',n,ps,exps,excess,flush=True)
                raise RuntimeError('check witness independently and in Lean')
            assert len(witness)==len(set(witness)) and sum(witness)==excess
            assert all(n%d==0 and 0<d<n for d in witness)
        stats['semiperfect']+=1
        if len(ps)==k and excess>0:
            # Test deficiency at every immediate proper divisor n/p.
            if all(sigma//((p**(a+1)-1)//(p-1))*((p**a-1)//(p-1)) < 2*(n//p)
                   for p,a in zip(ps,exps)):
                stats['primitive']+=1
        max_n=max(max_n,n)

    def fixed_support(ps,exps,free):
        powers=[p**a for p,a in zip(ps,exps)]
        sums=[(p*t-1)//(p-1) for p,t in zip(ps,powers)]
        floors=list(exps)
        top=math.prod(p if free&(1<<i) else sums[i] for i,p in enumerate(ps))
        bottom=math.prod(p-1 if free&(1<<i) else powers[i] for i,p in enumerate(ps))
        def split(n,sigma,top,bottom,mask):
            stats['boxes']+=1
            if sigma>=2*n:
                certify(ps,tuple(floors),n,sigma)
                return
            if top<=2*bottom:
                stats['deficient']+=1
                return
            j=min((j for j in range(k) if mask&(1<<j)),
                  key=lambda j:ps[j]*powers[j])
            p=ps[j]
            split(n,sigma,top//p*sums[j],bottom//(p-1)*powers[j],mask^(1<<j))
            old=sums[j]
            powers[j]*=p
            sums[j]+=powers[j]
            floors[j]+=1
            split(n*p,sigma//old*sums[j],top,bottom,mask)
            floors[j]-=1
            sums[j]=old
            powers[j]//=p
        split(math.prod(powers),math.prod(sums),top,bottom,free)

    def last(ps,exps,free,start,stop):
        stats['terminal_intervals']+=1
        ratios=[factor(p,a) for p,a in zip(ps,exps)]
        lo=math.prod(ratios)
        if lo>=2:
            visit(ps,exps,free)
            return
        upper=math.prod(Fraction(p,p-1) if free&(1<<j) else ratios[j]
                        for j,p in enumerate(ps))
        if upper<2:
            edge=2/(2-upper)
            stop=min(stop,(edge.numerator-1)//edge.denominator)
        if stop<start: return
        if audit:
            ds=divisors(ps,exps)
            n=ds.pop()
            proper=sum(ds)
            safe=proper_middle(ds)
            if safe is not None: check_middle(ds,safe)
        else:
            n,proper,safe=prefix_data(ps,exps)
        D=n-proper
        if not audit and not free and safe is not None and proper and safe<=n:
            gap=max(1,safe)
            g=math.gcd(2*n,n+proper)
            if (2*n*gap+2*safe*D<=(proper+1)*D and n+2*safe<=3*proper+1
                    and safe//g<=10000):
                stats['uniform_terminal']+=1
                sigma=n+proper
                # q below sigma/D already gives an abundant linear extension.
                # Its excess must be positive, below H and divisible by g.
                # At equality the extension is perfect. Above sigma/D, only
                # ceil(sigma/D) can ever be abundant at a higher exponent.
                candidates=set()
                if sigma%D: candidates.add(sigma//D+1)
                for e in range(g,safe,g):
                    if (sigma-e)%D==0: candidates.add((sigma-e)//D)
                for q in sorted(candidates):
                    if start<=q<=stop and prime(q):
                        visit(ps+(q,),exps+(1,),1<<len(ps))
                return
        chunks=[(start,stop)]
        if safe is not None:
            # Using all q*d for proper d|n leaves q*D to be represented
            # by divisors of n alone. The prime q does not divide n.
            for off in (0,n):
                chunks=remove_band(chunks,(off+safe+D-1)//D,(off+proper-safe)//D)
            if not audit and proper:
                p_min,p_max=inheritance_range(n,proper,safe)
                # At the prefix floor the linear terminal has excess S-D*q.
                # Any higher exponent gives a multiple of this semiperfect n*q.
                p_max=min(p_max,(n+proper-safe)//D)
                chunks=remove_band(chunks,p_min,p_max)
        stats['covered_integers']+=stop-start+1-sum(b-a+1 for a,b in chunks)
        for a,b in chunks:
            if b-a<=160 or not free or max(exps)>=100:
                for q in range(a|1,b+1,2):
                    if prime(q):
                        visit(ps+(q,),exps+(1,),free|(1<<len(ps)))
                continue
            j=min((j for j in range(len(ps)) if free&(1<<j)),
                  key=lambda j:ps[j]**(exps[j]+1))
            last(ps,exps,free^(1<<j),a,b)
            raised=list(exps)
            raised[j]+=1
            last(ps,tuple(raised),free,a,b)

    def visit(ps,exps,free,resume_min=0,resume_max=None):
        nonlocal max_n,max_last
        if len(ps)==k and not audit:
            fixed_support(ps,exps,free)
            return
        stats['boxes']+=1
        ratios=[factor(p,a) for p,a in zip(ps,exps)]
        lo=math.prod(ratios)
        if lo>=2:
            n=math.prod(p**a for p,a in zip(ps,exps))
            sigma=math.prod((p**(a+1)-1)//(p-1) for p,a in zip(ps,exps))
            assert lo==Fraction(sigma,n)
            certify(ps,exps,n,sigma)
            return
        upper=math.prod(Fraction(p,p-1) if free&(1<<j) else ratios[j]
                        for j,p in enumerate(ps))
        r=k-len(ps)
        if cover and not audit and r>=2 and len(ps)-free.bit_count()>=2:
            fixed=tuple(i for i in range(len(ps)) if not free&(1<<i))
            if excludes_extensions(tuple(ps[i] for i in fixed),tuple(exps[i] for i in fixed),k-len(fixed)):
                stats['excluded_by_core']+=1
                return
        start=max(ps[-1]+2,next_min) if len(ps)==len(initial) else ps[-1]+2
        start=max(start,resume_min)
        if upper*math.prod(Fraction(p,p-1) for p in next_primes(start,r))<=2:
            stats['deficient']+=1
            return
        # Extra primes force a finite bound whenever the prefix supremum
        # is below 2. Bounds beyond the requested prime table stay open.
        if r and upper<2:
            bound=2*r/(2-upper)
            maximum=(bound.numerator-1)//bound.denominator
            if resume_max is not None:
                maximum=min(maximum,resume_max)
            probe=start
            if r==1: max_last=max(max_last,maximum)
            if cover and r==1 and maximum-start>(1200 if audit else 300):
                last(ps,exps,free,start,maximum)
                return
            while probe<=maximum:
                new=next_primes(probe,r)
                if upper*math.prod(Fraction(p,p-1) for p in new)<=2: break
                p=new[0]
                if p>cap and not (cover and r==1):
                    undecided.append((ps,exps,free,p,maximum))
                    if pending is not None:
                        print(json.dumps(undecided[-1]),file=pending,flush=True)
                    break
                visit(ps+(p,),exps+(1,),free|(1<<len(ps)))
                probe=p+2
            return
        if not free: raise AssertionError((ps,exps,lo,upper,r))
        j=min((j for j in range(len(ps)) if free&(1<<j)),
              key=lambda j:ps[j]**(exps[j]+1))
        visit(ps,exps,free^(1<<j),resume_min,resume_max)
        raised=list(exps)
        raised[j]+=1
        visit(ps,tuple(raised),free,resume_min,resume_max)
    if resume is None:
        visit(tuple(initial),(1,)*len(initial),(1<<len(initial))-1)
    else:
        for line in resume:
            ps,exps,free,lower,upper=json.loads(line)
            assert ps[:len(initial)]==initial and len(ps)==len(exps)<k
            assert ps==sorted(set(ps)) and all(prime(p) for p in ps)
            assert min(exps)>=1 and 0<=free<1<<len(ps) and ps[-1]<lower<=upper
            stats['resumed']+=1
            visit(tuple(ps),tuple(exps),free,lower,upper)
    print(f'k={k} initial={initial} next_min={next_min} cap={cap} '
          f'counts={dict(stats)} maximal_certified_leaf={max_n} '
          f'largest_final_bound={max_last} deferred={len(undecided)}',flush=True)
    for row in undecided[:10]: print('deferred',row,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('initial',nargs='+',type=int)
    parser.add_argument('--k',type=int,default=6)
    parser.add_argument('--next-min',type=int,default=3)
    parser.add_argument('--cap',type=int,default=10000)
    parser.add_argument('--cover',action='store_true')
    parser.add_argument('--audit',action='store_true')
    parser.add_argument('--pending',type=argparse.FileType('x'),
                        help='write each uncovered prime/exponent box to a fresh JSONL file')
    parser.add_argument('--resume',type=argparse.FileType('r'),
                        help='check only the prime/exponent boxes in a saved frontier')
    args=parser.parse_args()
    assert len(args.initial)<=args.k and sorted(set(args.initial))==args.initial
    assert all(p>2 and prime(p) for p in args.initial)
    explore(args.k,args.initial,args.next_min,args.cap,args.cover,args.audit,args.pending,args.resume)
