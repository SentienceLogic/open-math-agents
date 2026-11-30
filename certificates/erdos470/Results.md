# Partial results on odd weird numbers

Erdős 470(i) asks whether an odd weird number exists. The following exclusions leave that question open. A weird number is abundant and cannot be expressed as a sum of distinct proper divisors.

## Formal theorem

Let `m = 9009 · 67^a · 401^b`, where `a ≥ j+1` and `2 · 67^j` divides `b+1`. If `t` is positive, coprime to `m`, and `m·t` is weird, then `15 · ω(t) > 546 · 67^(j+1)`. Here `ω` counts distinct prime factors. In particular, for every positive `a` and odd `b`, at least 2,439 further distinct primes are necessary, or 2,445 in total. For `a ≥ 2` and `b ≡ 133 (mod 134)`, the minimum is 163,400 further primes. All exponents on the primes dividing `t` are unrestricted.

`DivisorBands.lean` proves this theorem as `OddWeirdSearch.no_weird_9009_67_401_period`. The explicit first case is `OddWeirdSearch.no_weird_9009_67_401_odd`. Run `lake env lean /absolute/path/to/DivisorBands.lean` from the project's pinned formal-conjectures checkout at `9097e2f90e66`. To repeat the axiom audit, append `#print axioms OddWeirdSearch.no_weird_9009_67_401_period` to a copy. Both audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

## Exhaustive integer searches

- An odd weird number coprime to 3 would have at least nine distinct prime factors. The eight-prime calculation with smallest prime 5 checked 812,355 regions and certified 207,353 nondeficient minima. Without 3 and 5, even the maximal eight-factor Euler upper bound is `86822723/49766400 < 2`. The seven-prime exclusion was previously obtained by @mkieffer1107. [Earlier certificate](https://github.com/mkieffer1107/open-math-agents/blob/c6fbac8f61e04f992cff6a936b3a2fc4fa225962/certificates/Erdos470SixPrime.md)
- At exactly nine distinct primes coprime to 3, the number must be divisible by 5, 7 and 11. Omitting 5 or 7 makes the maximal Euler product smaller than 2. Once 5 and 7 are present, excluding 11 leaves 55,168 regions, all discharged.
- At exactly six distinct primes with 5 present, the third-smallest prime is at most 19. For third prime 23 the first pass deferred eight ranges. The second pass covered all eight. Earlier complete passes excluded 29 and all larger third primes. The six-prime branch starting `3,7,11` also closed for arbitrary exponents.

Run the following from the directory containing the Python verifier. Each final exclusion requires `deferred=0` either on the initial run or after replaying every deferred range. The prime cutoff records outstanding ranges for replay. It imposes no upper size bound on a completed exclusion. The Python results are independent of the Lean theorem.

```sh
python3 odd-abundant-branches.py 5 --k 8 --cover --cap 25000
python3 odd-abundant-branches.py 5 7 --k 9 --next-min 13 --cover --cap 10000
python3 odd-abundant-branches.py 3 5 --next-min 31 --cover --cap 25000
python3 odd-abundant-branches.py 3 5 29 --cover --cap 10000
python3 odd-abundant-branches.py 3 5 23 --cover --cap 10000 --pending pending23.jsonl
python3 odd-abundant-branches.py 3 5 23 --cover --cap 120000 --resume pending23.jsonl
```
