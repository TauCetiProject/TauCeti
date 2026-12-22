/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
public import TauCeti.NumberTheory.WeilPolynomial.RealWeil
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import TauCeti.NumberTheory.WeilPolynomial.Reciprocal

/-!
# The sign and the bounds of the abelian counts of a symmetric Weil polynomial

If a monic integer polynomial `P` is `q`-symmetric of genus `g` (`TauCeti.IsWeilSymmetric`), then
its `r`-th Weil power is `q ^ r`-symmetric of genus `g`. If moreover `P` is a Weil
`q`-polynomial, the abelian counts `A_r = ∏ (1 - αᵢ ^ r)` are nonnegative, so that the bounds
for `|A_r|` become bounds for `A_r`.

## Main results

* `TauCeti.IsWeilSymmetric.weilPower`: symmetry transports from `q` to `q ^ r`.
* `TauCeti.IsWeilPolynomial.eval_one_nonneg`: `0 ≤ P(1)` for a symmetric Weil polynomial.
* `TauCeti.IsWeilPolynomial.virtualAbvarCount_nonneg`,
  `TauCeti.IsWeilPolynomial.virtualAbvarCount_mem_Icc`: for a symmetric Weil polynomial of genus
  `g`, `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
-/

public section

namespace TauCeti

open Polynomial

/-- **Symmetry transports to Weil powers.** If a monic polynomial `P` is `q`-symmetric of genus
`g`, then its `r`-th Weil power is `q ^ r`-symmetric of genus `g`. -/
theorem IsWeilSymmetric.weilPower {q g : ℕ} {P : ℤ[X]} (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) (r : ℕ) : IsWeilSymmetric (q ^ r) g (TauCeti.weilPower hm r) := by
  have hd : (TauCeti.weilPower hm r).natDegree = 2 * g := by
    rw [natDegree_weilPower, hP.natDegree_eq]
  have h0 : (TauCeti.weilPower hm r).coeff 0 = ((q ^ r : ℕ) : ℤ) ^ g := by
    have h := neg_one_pow_mul_coeff_zero_weilPower hm r
    simp only [hP.natDegree_eq, (even_two_mul g).neg_one_pow, one_mul,
      hP.coeff_zero_of_monic hm] at h
    rw [h, Nat.cast_pow, pow_right_comm]
  rcases (q ^ r).eq_zero_or_pos with hq | hq
  · -- for `q ^ r = 0` only the constant term imposes a condition
    refine isWeilSymmetric_iff.2 ⟨hd, fun j hj ↦ ?_⟩
    rcases j.eq_zero_or_pos with rfl | hj0
    · have hlc : (TauCeti.weilPower hm r).coeff (2 * g) = 1 :=
        hd ▸ (monic_weilPower hm r).coeff_natDegree
      simpa [hlc] using h0
    · simp only [hq, Nat.cast_zero, zero_pow hj0.ne', zero_pow (by omega : g ≠ 0), zero_mul]
  · rw [isWeilSymmetric_iff_aroots_map_div (K := ℂ) hq hd, (monic_weilPower hm r).leadingCoeff,
      mul_one, aroots_weilPower]
    refine ⟨h0, ?_⟩
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    have hq0 : (q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun h ↦ by simp [h, zero_pow hr.ne'] at hq
    conv_rhs => rw [← hP.aroots_map_div hq0]
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ ↦ by simp [div_pow]

/-- A monic `q`-symmetric Weil `q`-polynomial `P` satisfies `0 ≤ P(1)`. -/
theorem IsWeilPolynomial.eval_one_nonneg {q g : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : 0 ≤ P.eval 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · -- all roots vanish, so `P(1) = 1`
    have h := virtualAbvarCount_eq hP.monic 1
    rw [virtualAbvarCount_one, Multiset.prod_eq_one] at h
    · exact (Int.cast_eq_one.1 h).symm ▸ zero_le_one
    · intro x hx
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
      have : α = 0 := by simpa using hP.norm_eq_of_mem_aroots hα
      simp [this]
  -- `P(1) = h(1 + q)` for the real Weil polynomial `h`, whose roots are at most `2 √q`
  have hm : (realWeilPolynomial q g P).Monic :=
    monic_realWeilPolynomial (hs.natDegree_eq ▸ hP.monic.coeff_natDegree)
  have h1 : P.eval 1 = (realWeilPolynomial q g P).eval (1 + q : ℤ) := by
    simpa using hs.aeval_eq_pow_mul_aeval_add (A := ℤ) hq (one_mul _)
  have h2 : 0 ≤ ((realWeilPolynomial q g P).map (Int.castRingHom ℝ)).eval ((1 + q : ℤ) : ℝ) := by
    refine zero_le_eval_of_roots_le_of_leadingCoeff_nonneg (fun y hy ↦ ?_)
      (by simp [(hm.map _).leadingCoeff])
    have hy' : (y : ℂ) ∈ (realWeilPolynomial q g P).aroots ℂ := by
      refine mem_aroots.2 ⟨hm.ne_zero, ?_⟩
      have hy0 : aeval y (realWeilPolynomial q g P) = 0 := by
        rwa [aeval_def, eval₂_eq_eval_map]
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hy0, map_zero]
    have hbound := ((isWeilPolynomial_iff_realWeilPolynomial hq hs hP.monic).1 hP _ hy').2
    rw [Complex.ofReal_re] at hbound
    have hsqrt : 2 * √(q : ℝ) ≤ 1 + q := by
      nlinarith [sq_nonneg (√(q : ℝ) - 1), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
    push_cast
    exact (le_abs_self y).trans (hbound.trans hsqrt)
  rw [eval_intCast_map, eq_intCast, Int.cast_id] at h2
  rw [h1]
  exact_mod_cast h2

/-- **The abelian counts are nonnegative.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `0 ≤ A_r` for every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_nonneg {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    0 ≤ virtualAbvarCount hP.monic r := by
  rw [virtualAbvarCount_def]
  exact (hP.weilPower r).eval_one_nonneg (hs.weilPower hP.monic r)

/-- **The bounds for the abelian counts.** If `P` is a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, then `(√q ^ r - 1) ^ (2 g) ≤ A_r ≤ (√q ^ r + 1) ^ (2 g)` for
every `r`. -/
theorem IsWeilPolynomial.virtualAbvarCount_mem_Icc {q g : ℕ} {P : ℤ[X]}
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) (r : ℕ) :
    (virtualAbvarCount hP.monic r : ℝ) ∈
      Set.Icc ((Real.sqrt q ^ r - 1) ^ (2 * g)) ((Real.sqrt q ^ r + 1) ^ (2 * g)) := by
  have h0 : (0 : ℝ) ≤ virtualAbvarCount hP.monic r :=
    Int.cast_nonneg (hP.virtualAbvarCount_nonneg hs r)
  rw [← hs.natDegree_eq, Set.mem_Icc]
  have hlo := hP.le_abs_virtualAbvarCount r
  have hhi := hP.abs_virtualAbvarCount_le r
  rw [abs_of_nonneg h0] at hlo hhi
  exact ⟨hlo, hhi⟩

end TauCeti
