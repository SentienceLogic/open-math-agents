import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

namespace OddWeirdSearch

/-- In the dilated summand use the endpoints and its central interval. -/
private def bandDigit (h u b : ℕ) : Prop :=
  b = 0 ∨ (h ≤ b ∧ b + h ≤ u) ∨ b = u

private theorem band_decompose (t u p h x : ℕ)
    (hu : 2*h ≤ u) (ht : 2*h ≤ t)
    (hgap : p * max 1 h + 2*h ≤ t+1)
    (hlo : h ≤ x) (hhi : x+h ≤ t+p*u) :
    ∃ a b, h ≤ a ∧ a+h ≤ t ∧ bandDigit h u b ∧ x = a+p*b := by
  classical
  let s := (Finset.range (u+1)).filter (fun b => bandDigit h u b ∧ h+p*b ≤ x)
  have hz : 0 ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), Or.inl rfl, by simpa using hlo⟩
  let b := s.max' ⟨0,hz⟩
  have hb : b ∈ s := Finset.max'_mem s _
  obtain ⟨hb0,hbD,hbx⟩ := Finset.mem_filter.mp hb
  have hbu := Finset.mem_range.mp hb0
  refine ⟨x-p*b,b,by omega,?_,hbD,by omega⟩
  by_cases he : b=u
  · rw [he] at hbx ⊢
    omega
  · have hg1 : 1 ≤ max 1 h := le_max_left _ _
    have hgh : h ≤ max 1 h := le_max_right _ _
    have next : ∃ c, b<c ∧ c≤u ∧ c≤b+max 1 h ∧ bandDigit h u c := by
      by_cases small : b+1<h
      · refine ⟨h,by omega,by omega,by omega,Or.inr (Or.inl ⟨le_rfl,by omega⟩)⟩
      · by_cases mid : b+1+h≤u
        · exact ⟨b+1,by omega,by omega,by omega,Or.inr (Or.inl ⟨by omega,mid⟩)⟩
        · exact ⟨u,by omega,le_rfl,by omega,Or.inr (Or.inr rfl)⟩
    obtain ⟨c,hbc,hcu,hcg,hcD⟩ := next
    have hx : x < h+p*c := by
      by_contra! hc
      have hcs : c ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hcD,hc⟩
      have hmax : c ≤ b := Finset.le_max' s c hcs
      omega
    have hc := Nat.mul_le_mul_left p hcg
    rw [Nat.mul_add] at hc
    omega

/-- A second translate by m closes the central interval after combining
the original band with the dilated digit set. -/
theorem translated_band_decompose (m t u p h x : ℕ)
    (hu : 2*h ≤ u) (ht : 2*h ≤ t)
    (hgap : p * max 1 h + 2*h ≤ t+1)
    (hjoin : m+2*h ≤ t+p*u+1) (hlo : h ≤ x) (hhi : x+h ≤ m+t+p*u) :
    ∃ a b, ((h≤a ∧ a+h≤t) ∨ (m+h≤a ∧ a+h≤m+t)) ∧
      (b=0 ∨ (h≤b ∧ b+h≤u) ∨ b=u) ∧ x=a+p*b := by
  by_cases hx : x+h≤t+p*u
  · obtain ⟨a,b,l,r,hb,he⟩ := band_decompose t u p h x hu ht hgap hlo hx
    exact ⟨a,b,Or.inl ⟨l,r⟩,hb,he⟩
  · obtain ⟨a,b,l,r,hb,he⟩ := band_decompose t u p h (x-m) hu ht hgap (by omega) (by omega)
    exact ⟨m+a,b,Or.inr ⟨by omega,by omega⟩,hb,by omega⟩

def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

def attained (ds : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ ds, ∑ d ∈ s, d = x

def hasBand (m h : ℕ) : Prop :=
  2*h ≤ properSum m ∧
  ∀ x, h≤x → x+h≤properSum m → attained m.properDivisors x

private theorem power_proper_sum {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (k : ℕ) :
    properSum (m*p^(k+1)) = m + properSum m + p*properSum (m*p^k) := by
  have hgeom : (∑ i ∈ Finset.range (k+1+1), p^i) =
      1 + p*(∑ i ∈ Finset.range (k+1), p^i) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', Nat.add_comm]
  have s0 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
  have sk := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m*p^k)
  have sn := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m*p^(k+1))
  rw [(hc.pow_right k).sum_divisors_mul, Nat.sum_divisors_prime_pow hp] at sk
  rw [(hc.pow_right (k+1)).sum_divisors_mul, Nat.sum_divisors_prime_pow hp, hgeom,
    Nat.mul_add, Nat.mul_one] at sn
  change _ = properSum m + m at s0
  change _ = properSum (m*p^k) + m*p^k at sk
  change _ = properSum (m*p^(k+1)) + m*p^(k+1) at sn
  rw [Nat.mul_left_comm _ p, sk, s0] at sn
  rw [pow_succ] at sn ⊢
  nlinarith

private theorem prefix_attained {m h a : ℕ} (hm : 0<m) (hb : hasBand m h)
    (ha : (h≤a ∧ a+h≤properSum m) ∨ (m+h≤a ∧ a+h≤m+properSum m)) :
    attained m.divisors a := by
  classical
  rcases ha with ha | ha
  · obtain ⟨s,hs,he⟩ := hb.2 a ha.1 ha.2
    exact ⟨s,fun d hd => Nat.mem_divisors.mpr
      ⟨(Nat.mem_properDivisors.mp (hs hd)).1,by omega⟩,he⟩
  · obtain ⟨s,hs,he⟩ := hb.2 (a-m) (by omega) (by omega)
    have hms : m∉s := fun hmem => (Nat.mem_properDivisors.mp (hs hmem)).2.false
    refine ⟨insert m s,?_,?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
      · exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (hs hv)).1,by omega⟩
    · rw [Finset.sum_insert hms,he]
      omega

private theorem combine_digits {m v p a b : ℕ} (hm : 0<m) (hp : 0<p) (hn : ¬ p∣m)
    (hdv : m∣v*p) (hlt : m<v*p) (ha : attained m.divisors a)
    (hb : attained v.properDivisors b) : attained (v*p).properDivisors (a+p*b) := by
  classical
  obtain ⟨s,hs,hsa⟩ := ha
  obtain ⟨r,hr,hrb⟩ := hb
  let scaled := r.image (fun d => p*d)
  have apart : Disjoint s scaled := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hsc
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hsc
    exact hn (dvd_trans ⟨d,he.symm⟩ (Nat.mem_divisors.mp (hs hx)).1)
  refine ⟨s ∪ scaled,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hd := (Nat.mem_divisors.mp (hs hx)).1
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd hdv,lt_of_le_of_lt (Nat.le_of_dvd hm hd) hlt⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hd1,hd2⟩ := Nat.mem_properDivisors.mp (hr hd)
      rw [Nat.mul_comm v p]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hd1,Nat.mul_lt_mul_of_pos_left hd2 hp⟩
  · have he : ∑ d ∈ scaled, d = p * ∑ d ∈ r, d := by
      dsimp [scaled]
      rw [Finset.sum_image,Finset.mul_sum]
      intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hp hij
    rw [Finset.sum_union apart,he,hsa,hrb]

/-- A complete central band of proper-divisor subset sums survives all
positive powers of a new prime satisfying these two inequalities. -/
theorem prime_power_inherits_band {m p h : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) (hb : hasBand m h)
    (hgap : p * max 1 h + 2*h ≤ properSum m + 1)
    (hjoin : m + 2*h ≤ properSum m + p*properSum m + 1) (k : ℕ) :
    hasBand (m*p^k) h := by
  have aux : ∀ j : ℕ, properSum m ≤ properSum (m*p^j) ∧ hasBand (m*p^j) h := by
    intro j
    induction j with
    | zero => simpa using And.intro (le_refl (properSum m)) hb
    | succ j ih =>
      have he := power_proper_sum hp hc j
      have htotal : properSum m ≤ properSum (m*p^(j+1)) := by omega
      refine ⟨htotal,le_trans hb.1 htotal,?_⟩
      intro x hx hx'
      rw [he] at hx'
      have hmul := Nat.mul_le_mul_left p ih.1
      obtain ⟨a,b,ha,hb',hex⟩ := translated_band_decompose m (properSum m)
        (properSum (m*p^j)) p h x ih.2.1 hb.1 hgap (by omega) hx hx'
      have hdigit : attained (m*p^j).properDivisors b := by
        rcases hb' with rfl | hu | rfl
        · exact ⟨∅,Finset.empty_subset _,by simp⟩
        · exact ih.2.2 b hu.1 hu.2
        · exact ⟨_,Finset.Subset.rfl,rfl⟩
      have hnd : ¬ p∣m := hp.coprime_iff_not_dvd.mp hc.symm
      have hpow : 1 < p^(j+1) := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m*1<m*p^(j+1) := Nat.mul_lt_mul_of_pos_left hpow hm
      have hmdiv : m ∣ (m*p^j)*p := dvd_trans (dvd_mul_right m (p^j)) (dvd_mul_right _ p)
      have hm_lt' : m < (m*p^j)*p := by simpa [pow_succ,Nat.mul_assoc] using hm_lt
      rw [hex,pow_succ,← Nat.mul_assoc]
      exact combine_digits hm hp.pos hnd hmdiv hm_lt' (prefix_attained hm hb ha) hdigit
  exact (aux k).2

theorem pseudoperfect_of_band {n h : ℕ} (hn : 0<n) (hb : hasBand n h)
    (hlo : h≤n) (hhi : n+h≤properSum n) : n.Pseudoperfect :=
  ⟨hn,hb.2 n hlo hhi⟩

theorem weird_prime_power_excess_lt {m p h k : ℕ} (hm : 0<m) (hp : p.Prime)
    (hc : m.Coprime p) (hb : hasBand m h) (hsmall : h≤m)
    (hgap : p * max 1 h + 2*h ≤ properSum m + 1)
    (hjoin : m + 2*h ≤ properSum m + p*properSum m + 1)
    (hw : (m*p^k).Weird) : properSum (m*p^k) - m*p^k < h := by
  have extended := prime_power_inherits_band hm hp hc hb hgap hjoin k
  have hpos : 0 < p^k := pow_pos hp.pos _
  have hle : m*1 ≤ m*p^k := Nat.mul_le_mul_left m hpos
  have hab := hw.1
  change m*p^k < properSum (m*p^k) at hab
  by_contra! hn
  apply hw.2
  apply pseudoperfect_of_band (Nat.mul_pos hm hpos) extended (by simpa using le_trans hsmall (by simpa using hle : m≤m*p^k))
  omega

private theorem deficit_persists {m p d : ℕ} (hp : p.Prime) (hc : m.Coprime p)
    (hd : properSum m+d=m) (hfar : 2*m≤p*d) (k : ℕ) :
    properSum (m*p^k)+d ≤ m*p^k := by
  induction k with
  | zero => simpa using hd.le
  | succ k ih =>
    have h := Nat.mul_le_mul_left p ih
    rw [Nat.mul_add] at h
    rw [power_proper_sum hp hc k,pow_succ]
    nlinarith

/-- This sufficient condition on the prefix alone bounds the excess
for every new prime and every exponent. -/
theorem uniform_prime_power_excess_lt {m d h : ℕ} (hm : 0<m)
    (hd : properSum m+d=m) (hdpos : 0<d) (hb : hasBand m h) (hsmall : h≤m)
    (hwidth : 2*m*max 1 h + 2*h*d ≤ (properSum m+1)*d)
    (hjoin : m+2*h ≤ properSum m+2*properSum m+1)
    {p k : ℕ} (hp : p.Prime) (hc : m.Coprime p) (hw : (m*p^k).Weird) :
    properSum (m*p^k) - m*p^k < h := by
  have hab := hw.1
  change m*p^k < properSum (m*p^k) at hab
  have hnear : p*d < 2*m := by
    by_contra! hfar
    have := deficit_persists hp hc hd hfar k
    omega
  have hscale := Nat.mul_le_mul_right (max 1 h) hnear.le
  have hscaled : (p*max 1 h+2*h)*d ≤ (properSum m+1)*d := by
    calc
      _ = p*d*max 1 h+2*h*d := by ring
      _ ≤ 2*m*max 1 h+2*h*d := Nat.add_le_add_right hscale _
      _ ≤ _ := hwidth
  have hgap := Nat.le_of_mul_le_mul_right hscaled hdpos
  have hmul := Nat.mul_le_mul_right (properSum m) hp.two_le
  exact weird_prime_power_excess_lt hm hp hc hb hsmall hgap (by omega) hw

/-- A common divisor of the two abundance terms rules out every
positive excess smaller than the certified central-band threshold. -/
theorem no_weird_prime_power_extension {m d h g : ℕ} (hm : 0<m)
    (hd : properSum m+d=m) (hdpos : 0<d) (hb : hasBand m h) (hsmall : h≤m)
    (hwidth : 2*m*max 1 h+2*h*d ≤ (properSum m+1)*d)
    (hjoin : m+2*h ≤ properSum m+2*properSum m+1)
    (hg : h≤g) (hg₁ : g∣m+properSum m) (hg₂ : g∣2*m)
    {p k : ℕ} (hp : p.Prime) (hc : m.Coprime p) : ¬ (m*p^k).Weird := by
  intro hw
  have hlt := uniform_prime_power_excess_lt hm hd hdpos hb hsmall hwidth hjoin hp hc hw
  have hab := hw.1
  change m*p^k < properSum (m*p^k) at hab
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m*p^k)
  rw [(hc.pow_right k).sum_divisors_mul,Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=m)] at hsum
  change (properSum m+m)*_ = properSum (m*p^k)+m*p^k at hsum
  have hdv₁ : g∣properSum (m*p^k)+m*p^k := by
    rw [← hsum,Nat.add_comm (properSum m) m]
    exact dvd_mul_of_dvd_left hg₁ _
  have hdv₂ : g∣2*(m*p^k) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hg₂ _
  have hdiff := Nat.dvd_sub hdv₁ hdv₂
  have he : properSum (m*p^k)+m*p^k-2*(m*p^k) = properSum (m*p^k)-m*p^k := by omega
  rw [he] at hdiff
  have := Nat.le_of_dvd (by omega : 0<properSum (m*p^k)-m*p^k) hdiff
  omega

private def bandOn (s : Finset ℕ) (h : ℕ) : Prop :=
  2*h ≤ ∑ d ∈ s, d ∧ ∀ x, h≤x → x+h≤∑ d ∈ s, d → attained s x

private theorem band_insert {s : Finset ℕ} {h d : ℕ} (hb : bandOn s h)
    (hd : d∉s) (hw : d+2*h≤(∑ y ∈ s, y)+1) : bandOn (insert d s) h := by
  classical
  have hv := Finset.sum_insert (f := fun z : ℕ => z) hd
  constructor
  · rw [hv]
    exact le_trans hb.1 (by omega)
  · intro x l r
    rw [hv] at r
    by_cases small : x+h≤∑ y ∈ s,y
    · obtain ⟨a,ha,he⟩ := hb.2 x l small
      exact ⟨a,Finset.Subset.trans ha (Finset.subset_insert _ _),he⟩
    · obtain ⟨a,ha,he⟩ := hb.2 (x-d) (by omega) (by omega)
      refine ⟨insert d a,Finset.insert_subset_insert _ ha,?_⟩
      rw [Finset.sum_insert (fun hd' => hd (ha hd')),he]
      omega

private def insertList (s : Finset ℕ) : List ℕ → Finset ℕ
  | [] => s
  | d::ds => insertList (insert d s) ds

private def stepsOK (h : ℕ) (s : Finset ℕ) : List ℕ → Bool
  | [] => true
  | d::ds => decide (d∉s ∧ d+2*h≤(∑ y ∈ s,y)+1) && stepsOK h (insert d s) ds

private theorem band_list {s : Finset ℕ} {h : ℕ} (ds : List ℕ) (hb : bandOn s h)
    (ok : stepsOK h s ds = true) : bandOn (insertList s ds) h := by
  induction ds generalizing s with
  | nil => exact hb
  | cons d ds ih =>
    simp only [stepsOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih (band_insert hb ok.1.1 ok.1.2) ok.2

private def seed9009 : Finset ℕ := {1,3,7,9,11}
private def tail9009 : List ℕ := [13,21,33,39,63,77,91,99,117,143,231,273,429,693,819,1001,1287,3003]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem divisors9009 : insertList seed9009 tail9009 = Nat.properDivisors 9009 := by decide

private theorem total9009 : properSum 9009=8463 := by
  unfold properSum
  rw [← divisors9009]
  decide

theorem band_9009 : hasBand 9009 7 := by
  let seed := seed9009
  let tail := tail9009
  have small : ∀ x : Fin 32, 7≤x.val → x.val+7≤31 →
      x.val ∈ seed.powerset.image (fun a => ∑ y ∈ a,y) := by decide
  have total : ∑ d ∈ seed,d = 31 := by decide
  have hs : bandOn seed 7 := by
    constructor
    · rw [total]; decide
    · intro x l r
      rw [total] at r
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (small ⟨x,by omega⟩ l r)
      exact ⟨a,Finset.mem_powerset.mp ha,he⟩
  have h := band_list tail hs (by decide)
  rw [show insertList seed tail = Nat.properDivisors 9009 from divisors9009] at h
  exact h

def appendPowers (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => m
  | (q,a)::tail => appendPowers (m*q^a) tail

/-- Ascending new prime powers, each coprime to the prefix before it. -/
def orderedPowers (m low : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (q,a)::tail => q.Prime ∧ low≤q ∧ m.Coprime q ∧ orderedPowers (m*q^a) q tail

private abbrev divSum (n : ℕ) := ∑ d ∈ n.divisors,d

private theorem lower_bound_weaken {m lo hi : ℕ} {xs : List (ℕ × ℕ)} (hle : lo≤hi)
    (h : orderedPowers m hi xs) : orderedPowers m lo xs := by
  cases xs with
  | nil => trivial
  | cons pair tail =>
    obtain ⟨q,a⟩ := pair
    exact ⟨h.1,le_trans hle h.2.1,h.2.2⟩

private theorem geometric_barrier {q w : ℕ} (hp : q.Prime) (hw : w<q) (a : ℕ) :
    w * divSum (q^a) ≤ (w+1)*q^a := by
  unfold divSum
  rw [Nat.sum_divisors_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,Nat.add_mul,one_mul]
    have h := le_trans ih (Nat.mul_le_mul_right (q^a) hw)
    rw [← pow_succ'] at h
    omega

private theorem many_barrier {m low w : ℕ} {xs : List (ℕ × ℕ)} (hp : 0<low)
    (order : orderedPowers m low xs) (balance : w+xs.length=low)
    (small : low*divSum m≤2*m*w) :
    divSum (appendPowers m xs) ≤ 2*appendPowers m xs := by
  induction xs generalizing m w with
  | nil =>
    have we : w=low := by simpa using balance
    rw [we] at small
    have := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using small :
        low*divSum m≤low*(2*m)) hp
    exact this
  | cons pair xs ih =>
    obtain ⟨q,a⟩ := pair
    obtain ⟨hqp,hle,hcop,tail⟩ := order
    simp only [List.length_cons] at balance
    have hq := geometric_barrier hqp (by omega : w<q) a
    have h := Nat.mul_le_mul_right (divSum (q^a)) small
    have h' := Nat.mul_le_mul_left (2*m) hq
    apply ih (w:=w+1) (lower_bound_weaken hle tail) (by omega)
    change low*(∑ d ∈ (m*q^a).divisors,d) ≤ _
    rw [(hcop.pow_right a).sum_divisors_mul]
    change low*(divSum m*divSum (q^a))≤_
    calc
      _ = low*divSum m*divSum (q^a) := by ring
      _ ≤ 2*m*w*divSum (q^a) := h
      _ = 2*m*(w*divSum (q^a)) := by ring
      _ ≤ 2*m*((w+1)*q^a) := h'
      _ = _ := by ring

private theorem least_prime_bound {m low d : ℕ} {xs : List (ℕ × ℕ)}
    (hm : 0<m) (hp : 0<low) (ord : orderedPowers m low xs) (hd : properSum m+d=m)
    (hab : (appendPowers m xs).Abundant) : low*d<2*xs.length*m := by
  by_contra! hfar
  have hdle : d≤m := by omega
  have hcountM := le_trans hfar (Nat.mul_le_mul_left low hdle)
  have hcount := Nat.le_of_mul_le_mul_right hcountM hm
  have hw : low-xs.length+xs.length=low := by omega
  have hσ : divSum m = properSum m+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have haux : low*(properSum m+m) + low*d = 2*m*low := by
    calc
      _ = low*((properSum m+d)+m) := by ring
      _ = _ := by rw [hd]; ring
  have hlen : 2*m*(low-xs.length)+2*xs.length*m = 2*m*low := by
    calc
      _ = 2*m*(low-xs.length+xs.length) := by ring
      _ = _ := by rw [hw]
  have hbar := many_barrier hp ord hw (by rw [hσ]; omega)
  have hs : divSum (appendPowers m xs) = properSum (appendPowers m xs) + appendPowers m xs :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  change appendPowers m xs < properSum (appendPowers m xs) at hab
  omega

-- Scaling a witness is the argument in project reduction R3.H1 (@Stackcalw).
private theorem pseudo_mul {m v : ℕ} (hm : m.Pseudoperfect) (hv : 0<v) :
    (m*v).Pseudoperfect := by
  obtain ⟨hm,s,hs,he⟩ := hm
  refine ⟨Nat.mul_pos hm hv,s.image (fun i => i*v),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp (hs hi)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hd v,Nat.mul_lt_mul_of_pos_right hlt hv⟩
  · rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hv h),
      ← Finset.sum_mul,he]

private theorem pseudo_append {m low : ℕ} {xs : List (ℕ × ℕ)}
    (ord : orderedPowers m low xs) (hm : m.Pseudoperfect) :
    (appendPowers m xs).Pseudoperfect := by
  induction xs generalizing m low with
  | nil => exact hm
  | cons pair tail ih =>
    obtain ⟨q,a⟩ := pair
    exact ih ord.2.2.2 (pseudo_mul hm (pow_pos ord.1.pos _))

private theorem deficient_prefix_general {m low h g : ℕ} {xs : List (ℕ × ℕ)}
    (hmpos : 0<m) (hm : h≤m) (hg : h≤g) (ha : g∣divSum m) (hb : g∣2*m) (hc : hasBand m h)
    (ord : orderedPowers m low xs) (hw : (appendPowers m xs).Weird) : properSum m<m := by
  by_contra! h
  apply hw.2
  apply pseudo_append ord
  by_cases he : properSum m=m
  · exact ⟨hmpos,m.properDivisors,Finset.Subset.rfl,he⟩
  · have hs : divSum m=properSum m+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hd := Nat.dvd_sub ha hb
    rw [hs] at hd
    have hd' : properSum m+m-2*m=properSum m-m := by omega
    rw [hd'] at hd
    have := Nat.le_of_dvd (by omega : 0<properSum m-m) hd
    exact pseudoperfect_of_band hmpos hc hm (by omega)

private theorem deficient_prefix {m low : ℕ} {xs : List (ℕ × ℕ)}
    (hm : 7≤m) (ha : 546∣divSum m) (hb : 546∣2*m) (hc : hasBand m 7)
    (ord : orderedPowers m low xs) (hw : (appendPowers m xs).Weird) : properSum m<m :=
  deficient_prefix_general (by omega) hm (by decide) ha hb hc ord hw

private theorem many_9009_aux {xs : List (ℕ × ℕ)} {m u low : ℕ}
    (hu : 0<u) (hm : m=9009*u) (ht : 8463*u≤properSum m)
    (hg : 546∣divSum m) (hb : hasBand m 7)
    (ord : orderedPowers m low xs) (cap : xs.length≤36) :
    ¬ (appendPowers m xs).Weird := by
  induction xs generalizing m u low with
  | nil =>
    intro hw
    have hd : 546∣2*m := ⟨33*u,by rw [hm]; ring⟩
    have h := deficient_prefix (by omega) hg hd hb ord hw
    have hab := hw.1
    change m<properSum m at hab
    omega
  | cons pair tail ih =>
    obtain ⟨q,a⟩ := pair
    obtain ⟨hqp,hle,hcop,horder⟩ := ord
    intro hw
    have ord' : orderedPowers m q ((q,a)::tail) := ⟨hqp,le_rfl,hcop,horder⟩
    have hdvd : 546∣2*m := ⟨33*u,by rw [hm]; ring⟩
    have hdef := deficient_prefix (by omega) hg hdvd hb ord' hw
    let d := m-properSum m
    have hd : properSum m+d=m := by dsimp [d]; omega
    have hdpos : 0<d := by dsimp [d]; omega
    have hs : divSum m=properSum m+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hdiv := Nat.dvd_sub hdvd hg
    have hid : 2*m-divSum m=d := by omega
    rw [hid] at hdiv
    have hgmin := Nat.le_of_dvd hdpos hdiv
    have hnear := least_prime_bound (by omega : 0<m) hqp.pos ord' hd hw.1
    have hqd := Nat.mul_le_mul_left q hgmin
    have hcap := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 cap)
    have hwidth : q * max 1 7 + 2*7 ≤ properSum m+1 := by
      change q*7+14≤properSum m+1
      omega
    have hlarge := Nat.mul_le_mul_right (properSum m) hqp.two_le
    have hjoin : m+2*7≤properSum m+q*properSum m+1 := by omega
    have hb' := prime_power_inherits_band (by omega : 0<m) hqp hcop hb hwidth hjoin a
    have hmult : divSum (m*q^a)=divSum m*divSum (q^a) := (hcop.pow_right a).sum_divisors_mul
    have hg' : 546∣divSum (m*q^a) := hmult.symm ▸ dvd_mul_of_dvd_left hg _
    have hs' : divSum (m*q^a)=properSum (m*q^a)+m*q^a := Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hqsum : divSum (q^a)=properSum (q^a)+q^a := Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hmul := Nat.mul_le_mul_left (divSum m) (by omega : q^a≤divSum (q^a))
    rw [← hmult,hs,hs',Nat.add_mul] at hmul
    have grow : properSum m*q^a≤properSum (m*q^a) := by omega
    have ht' := le_trans (Nat.mul_le_mul_right (q^a) ht) grow
    rw [Nat.mul_assoc] at ht'
    apply ih (u:=u*q^a) (Nat.mul_pos hu (pow_pos hqp.pos _)) (by rw [hm]; ring)
        ht' hg' hb' horder (by simpa using Nat.le_of_succ_le cap)
    exact hw

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Starting at 9009, no product obtained by adjoining at most 36 distinct
new prime powers in ascending order is weird. There is no bound on exponents. -/
theorem no_weird_9009_add_36 {xs : List (ℕ × ℕ)}
    (ord : orderedPowers 9009 2 xs) (cap : xs.length≤36) :
    ¬ (appendPowers 9009 xs).Weird := by
  have hg : 546∣divSum 9009 := by
    change 546∣∑ d ∈ Nat.divisors 9009,d
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change 546∣properSum 9009+9009
    rw [total9009]; decide
  exact many_9009_aux (u:=1) (by decide) (by decide) (by rw [total9009]) hg band_9009 ord cap

private theorem ordered_factor_list (f : ℕ → ℕ) {l : List ℕ} {m low : ℕ}
    (sorted : l.Pairwise (· < ·))
    (good : ∀ p ∈ l, p.Prime ∧ low≤p ∧ m.Coprime p) :
    orderedPowers m low (l.map (fun p => (p,f p))) := by
  induction l generalizing m low with
  | nil => trivial
  | cons p tail ih =>
    obtain ⟨hp,hp0,hc⟩ := good p (by simp)
    obtain ⟨hne,ht⟩ := List.pairwise_cons.mp sorted
    refine ⟨hp,hp0,hc,ih ht ?_⟩
    intro q hq
    obtain ⟨hqp,_,hmq⟩ := good q (by simp [hq])
    have hlt := hne q hq
    exact ⟨hqp,hlt.le,hmq.mul_left (((Nat.coprime_primes hp hqp).mpr hlt.ne).pow_left _)⟩

private theorem append_factor_list (f : ℕ → ℕ) (l : List ℕ) (m : ℕ) :
    appendPowers m (l.map (fun p => (p,f p))) = m*(l.map (fun p => p^(f p))).prod := by
  induction l generalizing m with
  | nil => simp [appendPowers]
  | cons p tail ih => simp [appendPowers,ih,Nat.mul_assoc]

private theorem exclude_coprime_factor_list {m t c : ℕ} (ht : t≠0) (hc : m.Coprime t)
    (hk : t.primeFactors.card≤c)
    (exclude : ∀ {xs}, orderedPowers m 2 xs → xs.length≤c → ¬ (appendPowers m xs).Weird) :
    ¬ (m*t).Weird := by
  let l := t.primeFactors.sort
  have mem {p : ℕ} : p ∈ l ↔ p ∈ t.primeFactors := Finset.mem_sort _
  have sorted : l.Pairwise (· < ·) := t.primeFactors.sortedLT_sort.pairwise
  have ord := ordered_factor_list (m:=m) (low:=2) t.factorization sorted (by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors (mem.mp hp)
    exact ⟨h,h.two_le,hc.of_dvd_right (Nat.dvd_of_mem_primeFactors (mem.mp hp))⟩)
  have cnt : (l.map (fun p => (p,t.factorization p))).length≤c := by
    simpa [l] using hk
  have prod : (l.map (fun p => p^t.factorization p)).prod=t := by
    rw [← List.prod_toFinset _ (t.primeFactors.sort_nodup _)]
    simpa [l] using (Nat.prod_primeFactors_pow_factorization ht).symm
  have := exclude ord cnt
  rwa [append_factor_list,prod] at this

/-- Every multiplier coprime to 9009 giving a weird product would need
at least 37 distinct prime factors. -/
theorem no_weird_9009_mul {t : ℕ} (ht : t≠0) (hc : Nat.Coprime 9009 t)
    (hk : t.primeFactors.card≤36) : ¬ (9009*t).Weird :=
  exclude_coprime_factor_list ht hc hk no_weird_9009_add_36

private theorem proper_growth {m q a : ℕ} (hc : m.Coprime q) :
    properSum m*q^a≤properSum (m*q^a) := by
  have prod : divSum (m*q^a)=divSum m*divSum (q^a) := (hc.pow_right a).sum_divisors_mul
  have hs : divSum m=properSum m+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hs' : divSum (m*q^a)=properSum (m*q^a)+m*q^a := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hq : divSum (q^a)=properSum (q^a)+q^a := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have mul := Nat.mul_le_mul_left (divSum m) (by omega : q^a≤divSum (q^a))
  rw [← prod,hs,hs',Nat.add_mul] at mul
  omega

private theorem scale_bound {a b d v : ℕ} (hv : 0<v) (bound : a+b≤d) : a*v+b≤d*v := by
  have hb := Nat.mul_le_mul_left b hv
  have hs := Nat.mul_le_mul_right v bound
  rw [Nat.add_mul] at hs
  simp at hb
  omega

private theorem exclude_ordered_core {xs : List (ℕ × ℕ)} {m low h g c : ℕ}
    (hm : 0<m) (hs : h≤m) (hg : 0<g) (hgH : h≤g)
    (hσ : g∣divSum m) (h2 : g∣2*m) (hb : hasBand m h)
    (width : 2*c*m*max 1 h+2*h*g≤properSum m*g) (join : m+2*h≤3*properSum m)
    (ord : orderedPowers m low xs) (cap : xs.length≤c) : ¬ (appendPowers m xs).Weird := by
  induction xs generalizing m low with
  | nil =>
    intro hw
    have hd := deficient_prefix_general hm hs hgH hσ h2 hb ord hw
    have hab := hw.1
    change m<properSum m at hab
    omega
  | cons pair tail ih =>
    obtain ⟨q,a⟩ := pair
    obtain ⟨hp,_,hc,rest⟩ := ord
    intro hw
    have ord' : orderedPowers m q ((q,a)::tail) := ⟨hp,le_rfl,hc,rest⟩
    have hd := deficient_prefix_general hm hs hgH hσ h2 hb ord' hw
    have sum : divSum m=properSum m+m := Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hdvd := Nat.dvd_sub h2 hσ
    rw [show 2*m-divSum m=m-properSum m by omega] at hdvd
    have minh := Nat.le_of_dvd (by omega : 0<m-properSum m) hdvd
    have least := least_prime_bound hm hp.pos ord' (d:=m-properSum m) (by omega) hw.1
    have small : q*g≤2*c*m := le_trans (Nat.mul_le_mul_left q minh)
      (le_trans least.le (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 cap)))
    have widths : (q*max 1 h+2*h)*g≤properSum m*g := by
      calc
        _ = (q*g)*max 1 h+2*h*g := by ring
        _ ≤ _ := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ small) _) width
    have hgap := Nat.le_of_mul_le_mul_right widths hg
    have hjoin := Nat.mul_le_mul_right (properSum m) hp.two_le
    have inherit := prime_power_inherits_band hm hp hc hb (by omega) (by omega) a
    have power := pow_pos hp.pos a
    have grows := proper_growth (a:=a) hc
    have prod : divSum (m*q^a)=divSum m*divSum (q^a) := (hc.pow_right a).sum_divisors_mul
    have width' : 2*c*(m*q^a)*max 1 h+2*h*g≤properSum (m*q^a)*g := by
      calc
        _ = (2*c*m*max 1 h)*(q^a)+2*h*g := by ring
        _ ≤ _ := scale_bound power width
        _ = (properSum m*q^a)*g := by ring
        _ ≤ _ := Nat.mul_le_mul_right g grows
    have join' : m*q^a+2*h≤3*properSum (m*q^a) := by
      calc
        _ ≤ _ := scale_bound power join
        _ = 3*(properSum m*q^a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 3 grows
    have hmle : m≤m*q^a := by simpa using Nat.mul_le_mul_left m power
    apply ih (Nat.mul_pos hm power) (le_trans hs hmle) (prod.symm ▸ dvd_mul_of_dvd_left hσ _)
       (by rw [← Nat.mul_assoc]; exact dvd_mul_of_dvd_left h2 _) inherit width' join' rest
       (by simpa using Nat.le_of_succ_le cap)
    exact hw

/-- A central subset-sum interval and a common divisor give an explicit
bound on the number of new primes, regardless of their exponents. -/
theorem no_weird_of_core {m t h g c : ℕ} (hm : 0<m) (hs : h≤m) (hg : 0<g) (hgH : h≤g)
    (hσ : g∣∑ d ∈ m.divisors,d) (h2 : g∣2*m) (hb : hasBand m h)
    (width : 2*c*m*max 1 h+2*h*g≤properSum m*g) (join : m+2*h≤3*properSum m)
    (ht : t≠0) (hc : m.Coprime t) (hk : t.primeFactors.card≤c) : ¬ (m*t).Weird :=
  exclude_coprime_factor_list ht hc hk (fun ord cap =>
    exclude_ordered_core hm hs hg hgH hσ h2 hb width join ord cap)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- A fixed six-prime support gives arbitrarily large exclusions. The
power congruence makes a power of 67 divide the divisor sum of 401^b. -/
theorem no_weird_9009_67_401 {a b k t c : ℕ} (hka : k≤a)
    (period : 401^(b+1) ≡ 1 [MOD 67^k]) (limit : 15*c≤546*67^k)
    (ht : t≠0) (cop : (9009*67^a*401^b).Coprime t) (cnt : t.primeFactors.card≤c) :
    ¬ (9009*67^a*401^b*t).Weird := by
  let v := 9009*67^a
  let m := v*401^b
  let u := 67^a*401^b
  let g := 546*67^k
  have p67 : Nat.Prime 67 := by decide
  have p401 : Nat.Prime 401 := by decide
  have cop67 : Nat.Coprime 9009 67 := by decide
  have cop401 : v.Coprime 401 := (by decide : Nat.Coprime 9009 401).mul_left
    ((by decide : Nat.Coprime 67 401).pow_left a)
  have posa : 0<67^a := pow_pos (by decide) _
  have posb : 0<401^b := pow_pos (by decide) _
  have posk : 0<67^k := pow_pos (by decide) _
  have hu : 0<u := Nat.mul_pos posa posb
  have hm : m=9009*u := by dsimp [m,v,u]; ring
  have hv : 0<v := Nat.mul_pos (by decide) posa
  have ht1 := proper_growth (a:=a) cop67
  rw [total9009] at ht1
  change 8463*67^a≤properSum v at ht1
  have ht2 := proper_growth (a:=b) cop401
  have total : 8463*u≤properSum m := by
    dsimp [u,m]
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ ht1) ht2
  have bv : hasBand v 7 := prime_power_inherits_band (by decide) p67 cop67 band_9009
    (by rw [total9009]; decide) (by rw [total9009]; decide) a
  have bm : hasBand m 7 := prime_power_inherits_band hv p401 cop401 bv
    (by change 401*7+14≤properSum v+1; omega)
    (by change 9009*67^a+14≤properSum v+401*properSum v+1; omega) b
  have div0 : 546∣divSum 9009 := by
    change 546∣∑ d ∈ Nat.divisors 9009,d
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change 546∣properSum 9009+9009
    rw [total9009]; decide
  have div401 : 67^k∣divSum (401^b) := by
    have raw := (Nat.modEq_iff_dvd' (pow_pos (by decide : 0<(401:ℕ)) (b+1))).mp period.symm
    have geom : (∑ i ∈ Finset.range (b+1), (401:ℕ)^i)*400=401^(b+1)-1 :=
      geom_sum_mul_of_one_le (by decide : 1≤(401:ℕ)) (b+1)
    have mult : 67^k ∣ (∑ i ∈ Finset.range (b+1), (401:ℕ)^i)*400 := geom.symm ▸ raw
    unfold divSum
    rw [Nat.sum_divisors_prime_pow p401]
    exact ((by decide : Nat.Coprime 67 400).pow_left k).dvd_of_dvd_mul_right mult
  have sigma : g∣divSum m := by
    change _∣∑ d ∈ (v*401^b).divisors,d
    rw [(cop401.pow_right b).sum_divisors_mul]
    change _∣(∑ d ∈ (9009*67^a).divisors,d)*divSum (401^b)
    rw [(cop67.pow_right a).sum_divisors_mul]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left div0 _) div401
  have two : g∣2*m := by
    have h := Nat.mul_dvd_mul (by decide : 546∣2*9009) (pow_dvd_pow 67 hka)
    change _∣2*(9009*67^a*401^b)
    simpa only [Nat.mul_assoc] using (dvd_mul_of_dvd_left h (401^b))
  have width : 2*c*m*max 1 7+2*7*g≤properSum m*g := by
    change 2*c*m*7+14*g≤properSum m*g
    calc
      _ ≤ 8409*u*(15*c)+14*g := by rw [hm]; nlinarith only [Nat.zero_le (c*u)]
      _ ≤ 8409*u*g+14*g := Nat.add_le_add_right (Nat.mul_le_mul_left _ limit) _
      _ = (8409*u+14)*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by omega) total)
  apply no_weird_of_core (m:=m) (h:=7) (g:=g) (by omega) (by omega)
    (by dsimp [g]; omega) (by dsimp [g]; omega) sigma two bm width (by omega) ht cop cnt

/-- Euler's theorem gives explicit exponent classes for every power of 67. -/
theorem no_weird_9009_67_401_totient {a b k t c : ℕ} (hka : k≤a)
    (period : (67^k).totient∣b+1) (limit : 15*c≤546*67^k)
    (ht : t≠0) (cop : (9009*67^a*401^b).Coprime t) (cnt : t.primeFactors.card≤c) :
    ¬ (9009*67^a*401^b*t).Weird := by
  obtain ⟨j,hj⟩ := period
  have he := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 401 67).pow_right k)
  apply no_weird_9009_67_401 hka _ limit ht cop cnt
  rw [hj,pow_mul]
  simpa using he.pow j

private theorem period401 (k : ℕ) : 401^(2*67^k) ≡ 1 [MOD 67^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    let z := 401^(2*67^k)
    have pos : 0<z := pow_pos (by decide : 0<(401:ℕ)) _
    have small : z ≡ 1 [MOD 67] := by
      simpa [z,pow_mul] using (by decide : 401^2 ≡ 1 [MOD 67]).pow (67^k)
    have prev : 67^(k+1) ∣ z-1 := (Nat.modEq_iff_dvd' pos).mp ih.symm
    have hsum : (∑ i ∈ Finset.range 67, z^i) ≡ 67 [MOD 67] := by
      simpa using (Nat.ModEq.sum (s:=Finset.range 67) (fun i _ => small.pow i))
    have divsum := Nat.modEq_zero_iff_dvd.mp (hsum.trans (by decide : 67 ≡ 0 [MOD 67]))
    have both := Nat.mul_dvd_mul prev divsum
    have geom : (∑ i ∈ Finset.range 67, z^i)*(z-1)=z^67-1 := geom_sum_mul_of_one_le pos 67
    have div : 67^((k+1)+1) ∣ z^67-1 := by
      rw [pow_succ,← geom,Nat.mul_comm (∑ i ∈ Finset.range 67, z^i)]
      exact both
    have he : 2*67^(k+1)=(2*67^k)*67 := by rw [pow_succ]; ring
    rw [he,pow_mul]
    exact ((Nat.modEq_iff_dvd' (pow_pos pos 67)).mpr div).symm

/-- In the first class (j=0), any odd exponent on 401 and any positive
exponent on 67 require at least 2439 other prime factors for weirdness. -/
theorem no_weird_9009_67_401_period {a b j t c : ℕ} (hja : j+1≤a)
    (period : 2*67^j∣b+1) (limit : 15*c≤546*67^(j+1))
    (ht : t≠0) (cop : (9009*67^a*401^b).Coprime t) (cnt : t.primeFactors.card≤c) :
    ¬ (9009*67^a*401^b*t).Weird := by
  obtain ⟨i,hi⟩ := period
  apply no_weird_9009_67_401 hja _ limit ht cop cnt
  rw [hi,pow_mul]
  simpa using (period401 j).pow i

theorem no_weird_9009_67_401_odd {a b t : ℕ} (ha : 0<a) (hb : Odd b)
    (ht : t≠0) (cop : (9009*67^a*401^b).Coprime t) (cnt : t.primeFactors.card≤2438) :
    ¬ (9009*67^a*401^b*t).Weird := by
  obtain ⟨d,hd⟩ := hb
  apply no_weird_9009_67_401_period (j:=0) ha _ (by decide) ht cop cnt
  exact ⟨d+1,by omega⟩

end OddWeirdSearch
