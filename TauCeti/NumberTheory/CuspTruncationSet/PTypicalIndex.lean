/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CuspTruncationSet.Basic
public import TauCeti.RingTheory.WittVector.Big.TruncationSet.PTypicalLength
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The `p`-typical index function of a cusp

Let `a, b` be positive integers, `r` a natural number and `p` a prime not dividing `b`; when `a`
and `b` are coprime, `p` divides at most one of them, so this is no loss of generality. Write
`a = p ^ u * a'` with `p ∤ a'`. For `m` prime to `p` let `s` be the unique positive integer with
`ℓ(a,b,p^(s-1) m) ≤ r < ℓ(a,b,p^s m)`, or `0` if there is none. Hesselholt and Nikolaus define
`h(a,b,r,p,m)` to be `0` if `b ∣ m`, to be `min s u` if `a' ∣ m` but `b ∤ m`, and to be `s`
otherwise. Their theorem, which is not proved here, says that for coprime `a, b ≥ 2` and a perfect
field `k` of characteristic `p`, the group `K_{2r}(k[x,y]/(y^a - x^b),(x,y))` is the product of the
`p`-typical Witt vectors `W_h(k)` over the `m` prime to `p`.

The number `s` is the `p`-typical length of the cusp truncation set `S(a,b,r)` at `m`. We prove
that `h` is the `p`-typical length of its coprime part `T(a,b,r)`, and that for coprime `a` and `b`
the values of `h` add up to Sylvester's count `½(2r+1)(a-1)(b-1)`. By the first statement, the
product above is the one given by the `p`-typical splitting of `W_{T(a,b,r)}(k)`
(`TauCeti.BigWittVector.cuspQuotientPTypicalEquiv`).

## Main definitions

* `TauCeti.cuspPTypicalIndex a b r p m`: the index function `h(a,b,r,p,m)`.

## Main results

* `TauCeti.pTypicalLength_cuspTruncationSet_eq_add_one_iff`: the characterisation of `s`.
* `TauCeti.cuspPTypicalIndex_eq_pTypicalLength_cuspCoprimeSet`: `h(a,b,r,p,m)` is the `p`-typical
  length of `T(a,b,r)` at `m`.
* `TauCeti.mul_pow_mem_cuspCoprimeSet_iff`: for coprime `a` and `b`, `m p^j ∈ T(a,b,r)` iff
  `j < h(a,b,r,p,m)`.
* `TauCeti.two_mul_finsum_cuspPTypicalIndex`: for coprime `a` and `b`,
  `2 * ∑ h(a,b,r,p,m) = (2r+1)(a-1)(b-1)`, the sum running over the `m` not divisible by `p`.

## References

* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*, arXiv:1903.08295,
  Introduction.
* L. Hesselholt, *On the K-theory of planar cuspical curves and a new family of polytopes*,
  Contemp. Math. 620 (2014), Corollary 1.7.
-/

public section

namespace TauCeti

open BigWitt TruncationSet

variable {a b r p m s : ℕ}

/-! ### The `p`-typical lengths of `S(a,b,r)` -/

/-- For `p ≠ 0`, the `p`-typical length of `S(a,b,r)` at `m` is the unique `s + 1`
with `ℓ(a,b,m p^s) ≤ r < ℓ(a,b,m p^(s+1))`, if there is one. -/
theorem pTypicalLength_cuspTruncationSet_eq_add_one_iff (hp : p ≠ 0) :
    (cuspTruncationSet a b r).pTypicalLength p m = s + 1 ↔
      cuspCount a b (m * p ^ s) ≤ r ∧ r < cuspCount a b (m * p ^ (s + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h (j : ℕ) : 0 < m * p ^ j := by positivity
  simp [pTypicalLength_eq_add_one_iff, h]

/-- For positive `b` and `p ≠ 1`, if the prime-to-`p` part of `a` divides `m`, then `m * p ^ j` lies
in `S(a,b,r)` for only finitely many `j`. Here `a` and `b` need not be coprime. -/
theorem finite_setOf_mul_pow_mem_cuspTruncationSet (hb : 0 < b) (hp : p ≠ 1)
    (h : ordCompl[p] a ∣ m) (r : ℕ) : {j | m * p ^ j ∈ cuspTruncationSet a b r}.Finite := by
  obtain huniv | ⟨s, hs⟩ :=
    ((cuspTruncationSet a b r).isLowerSet_setOf_mul_pow_mem p m).eq_univ_or_Iio
  swap
  · exact hs ▸ Set.finite_Iio s
  -- Otherwise `a * (c * p ^ k)` lies in `S(a,b,r)` for all `k`, but `S(a,b,r) / a` is bounded.
  obtain ⟨c, rfl⟩ := h
  have hfin : ((TruncationSet.Ioc ((r + 1) * b) : TruncationSet) : Set ℕ).Finite := by
    simpa only [coe_Ioc] using Set.finite_Ioc _ _
  refine (Set.infinite_univ
    ((finite_setOf_mul_pow_mem hp hfin c).subset fun k _ ↦ ?_)).elim
  refine cuspTruncationSet_div_left_le hb a r (mem_div.2 ?_)
  have hk := Set.eq_univ_iff_forall.1 huniv (a.factorization p + k)
  rw [Set.mem_ofPred_eq] at hk
  convert hk using 1
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self a p]
  ring

/-! ### The index function -/

/-- The index function `h(a,b,r,p,m)` of Hesselholt and Nikolaus, for a prime `p` dividing neither
`b` nor `m`. Let `s` be the `p`-typical length of `S(a,b,r)` at `m` and write `a = p ^ u * a'` with
`p ∤ a'`. Then `h` is `0` if `b ∣ m`, it is `min s u` if `a' ∣ m` but `b ∤ m`, and it is `s`
otherwise. -/
noncomputable def cuspPTypicalIndex (a b r p m : ℕ) : ℕ :=
  if b ∣ m then 0
  else if ordCompl[p] a ∣ m then
    min ((cuspTruncationSet a b r).pTypicalLength p m) (a.factorization p)
  else (cuspTruncationSet a b r).pTypicalLength p m

theorem cuspPTypicalIndex_of_dvd_right (h : b ∣ m) : cuspPTypicalIndex a b r p m = 0 :=
  ite_eq_left h

theorem cuspPTypicalIndex_of_dvd_left (hb : ¬ b ∣ m) (ha : ordCompl[p] a ∣ m) :
    cuspPTypicalIndex a b r p m =
      min ((cuspTruncationSet a b r).pTypicalLength p m) (a.factorization p) := by
  rw [cuspPTypicalIndex, ite_eq_right hb, ite_eq_left ha]

theorem cuspPTypicalIndex_of_not_dvd (hb : ¬ b ∣ m) (ha : ¬ ordCompl[p] a ∣ m) :
    cuspPTypicalIndex a b r p m = (cuspTruncationSet a b r).pTypicalLength p m := by
  rw [cuspPTypicalIndex, ite_eq_right hb, ite_eq_right ha]

/-- For a prime `p` dividing neither `b` nor `m`, the index `h(a,b,r,p,m)` is the `p`-typical
length at `m` of the coprime part `T(a,b,r)` of the cusp truncation set. Here `a` and `b` need not
be coprime. -/
theorem cuspPTypicalIndex_eq_pTypicalLength_cuspCoprimeSet (hp : p.Prime) (hb : ¬ p ∣ b)
    (hm : ¬ p ∣ m) (a r : ℕ) :
    cuspPTypicalIndex a b r p m = (cuspCoprimeSet a b r).pTypicalLength p m := by
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h ↦ hb (h ▸ dvd_zero p)
  by_cases hbm : b ∣ m
  · rw [cuspPTypicalIndex_of_dvd_right hbm, pTypicalLength_eq_zero_of_notMem]
    exact fun h ↦ (mem_cuspCoprimeSet.1 h).2.2 hbm
  have hbm' : ¬ ordCompl[p] b ∣ m := by
    rwa [Nat.factorization_eq_zero_of_not_dvd hb, pow_zero, Nat.div_one]
  -- Remove the multiples of `a` and then those of `b`; the second step changes nothing.
  rw [cuspCoprimeSet_def, Set.insert_eq, ← withoutMultiples_withoutMultiples,
    pTypicalLength_withoutMultiples_of_not_dvd hp hbm']
  by_cases ham : ordCompl[p] a ∣ m
  · rw [cuspPTypicalIndex_of_dvd_left hbm ham, pTypicalLength_withoutMultiples_of_dvd hm
      (finite_setOf_mul_pow_mem_cuspTruncationSet hb₀ hp.ne_one ham r) ham]
  · rw [cuspPTypicalIndex_of_not_dvd hbm ham, pTypicalLength_withoutMultiples_of_not_dvd hp ham]

/-- For coprime `a` and `b`, a prime `p ∤ b` and `m` not divisible by `p`, the product
`m * p ^ j` lies in `T(a,b,r)` exactly when `j < h(a,b,r,p,m)`. -/
theorem mul_pow_mem_cuspCoprimeSet_iff (hp : p.Prime) (hb : ¬ p ∣ b) (hab : a.Coprime b)
    (hm : ¬ p ∣ m) (r j : ℕ) :
    m * p ^ j ∈ cuspCoprimeSet a b r ↔ j < cuspPTypicalIndex a b r p m := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp [cuspPTypicalIndex_of_dvd_right, mem_cuspCoprimeSet]
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h ↦ hb (h ▸ dvd_zero p)
  rw [cuspPTypicalIndex_eq_pTypicalLength_cuspCoprimeSet hp hb hm,
    mul_pow_mem_iff hp.ne_one (finite_cuspCoprimeSet ha hb₀ hab r)]

/-- **Sylvester's count, `p`-typically.** For coprime `a` and `b` and a prime `p ∤ b`, the indices
`h(a,b,r,p,m)` over all `m` not divisible by `p` add up to `½(2r+1)(a-1)(b-1)`. -/
theorem two_mul_finsum_cuspPTypicalIndex (hp : p.Prime) (hb : ¬ p ∣ b) (hab : a.Coprime b)
    (r : ℕ) :
    2 * ∑ᶠ (m : ℕ) (_ : ¬ p ∣ m), cuspPTypicalIndex a b r p m =
      (2 * r + 1) * (a - 1) * (b - 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp [cuspPTypicalIndex_of_dvd_right]
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h ↦ hb (h ▸ dvd_zero p)
  rw [← ncard_cuspCoprimeSet ha hb₀ hab,
    ← finsum_pTypicalLength hp.ne_one (finite_cuspCoprimeSet ha hb₀ hab r)]
  congr 1
  exact finsum_mem_congr (s := {m | ¬ p ∣ m}) rfl fun m hm ↦
    cuspPTypicalIndex_eq_pTypicalLength_cuspCoprimeSet hp hb hm a r

end TauCeti
