/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import Mathlib.Analysis.Polynomial.Order
import TauCeti.Analysis.Complex.Polynomial.LowerHalfPlane

/-!
# The real Weil polynomial criterion

For `0 < q`, a monic `q`-symmetric polynomial `P` of genus `g` is a Weil `q`-polynomial exactly
when every complex root of its real Weil polynomial `h_P` is a real number in
`[-2 √q, 2 √q]`. The roots correspond through `P(z) = z ^ g * h_P(z + q / z)`
(`TauCeti.IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`): for a root `z` of `P`, `z + q / z` is a
root of `h_P`, and for a root `u` of `h_P`, the roots of `z ^ 2 - u z + q` are roots of `P`.

## Main statements

* `TauCeti.isWeilPolynomial_iff_realWeilPolynomial`: for `0 < q` and a monic `q`-symmetric `P` of
  genus `g`, `IsWeilPolynomial q P` holds if and only if every
  `z ∈ (realWeilPolynomial q g P).aroots ℂ` has `z.im = 0` and `|z.re| ≤ 2 * √q`.
* `TauCeti.IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots`: for `0 < q` and a `q`-symmetric `P` of
  genus `g`, not necessarily monic, if every complex root of `realWeilPolynomial q g P` is real in
  `[-2 √q, 2 √q]`, then every complex root of `P` has absolute value `√q`.
* `TauCeti.isWeilPolynomial_weilLift`: for a monic `h ∈ ℤ[X]` whose complex roots are real numbers
  in `[-2 √q, 2 √q]`, the Weil lift `TauCeti.weilLift q h.natDegree h` is a Weil `q`-polynomial.
* `TauCeti.IsWeilPolynomial.eq_weilLift_realWeilPolynomial`: a symmetric Weil polynomial is the
  Weil lift of its real Weil polynomial, for every `q`, including `q = 0`.
* `TauCeti.IsWeilPolynomial.splits_realWeilPolynomial`,
  `TauCeti.IsWeilPolynomial.abs_le_of_mem_aroots_realWeilPolynomial`: the real Weil polynomial of a
  symmetric Weil polynomial splits over `ℝ`, with roots of absolute value at most `2 √q`.
* `TauCeti.IsWeilPolynomial.eval_one_nonneg`: `0 ≤ P(1)` for a Weil `q`-polynomial `P` which
  is `q`-symmetric of genus `g`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- For `0 < q` and a `q`-symmetric polynomial `P` of genus `g`, not necessarily monic: if every
complex root of the real Weil polynomial `h_P` is a real number in `[-2 √q, 2 √q]`, then every
complex root of `P` has absolute value `√q`. -/
theorem IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots (hq : 0 < q)
    (hP : IsWeilSymmetric q g P)
    (H : ∀ u ∈ (realWeilPolynomial q g P).aroots ℂ, u.im = 0 ∧ |u.re| ≤ 2 * √q) {z : ℂ}
    (hz : z ∈ P.aroots ℂ) : ‖z‖ = √q := by
  obtain ⟨hP0, hz⟩ := mem_aroots.1 hz
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  -- `z ≠ 0`, since the constant term of `P` is `q ^ g * leadingCoeff P ≠ 0`
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', hP.coeff_zero_eq,
      map_eq_zero_iff _ (RingHom.injective_int _)] at hz
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hq.ne')) hlc hz
  -- `u = z + q / z` is a root of `h_P`, hence real in `[-2 √q, 2 √q]`
  have hzw : z * (q / z) = q := mul_div_cancel₀ _ hz0
  have hu : z + q / z ∈ (realWeilPolynomial q g P).aroots ℂ := by
    -- `h_P ≠ 0`, since its coefficient of `X ^ g` is `leadingCoeff P ≠ 0`
    have hh : realWeilPolynomial q g P ≠ 0 := fun h0 ↦ hlc <| by
      rw [leadingCoeff, hP.natDegree_eq, ← coeff_realWeilPolynomial_self, h0, coeff_zero]
    refine mem_aroots.2 ⟨hh, ?_⟩
    rw [hP.aeval_eq_pow_mul_aeval_add hq hzw] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero g hz0)
  obtain ⟨him, hre⟩ := H _ hu
  exact norm_eq_sqrt_of_im_add_div_eq_zero (Nat.cast_nonneg q) hz0 (by simpa using him)
    (by simpa using hre)

/-- **The real Weil polynomial criterion.** For `0 < q`, a monic `q`-symmetric polynomial `P` of
genus `g` is a Weil `q`-polynomial if and only if every complex root of its real Weil polynomial
is a real number in `[-2 √q, 2 √q]`. -/
theorem isWeilPolynomial_iff_realWeilPolynomial (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) : IsWeilPolynomial q P ↔
      ∀ z ∈ (realWeilPolynomial q g P).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q := by
  refine ⟨fun hW u hu ↦ ?_, fun H ↦ ⟨hm, fun _ hz ↦ hP.norm_eq_sqrt_of_mem_aroots hq H hz⟩⟩
  obtain ⟨-, hu⟩ := mem_aroots.1 hu
  -- each root `z` of `z ^ 2 - u z + q` is a root of `P`, since `z * (u - z) = q`
  refine im_eq_zero_and_abs_re_le_of_forall_norm_eq_sqrt fun z hz ↦
    hW.norm_eq_of_mem_aroots <| mem_aroots.2 ⟨hW.monic.ne_zero, ?_⟩
  rw [Complex.ofReal_natCast] at hz
  rw [hP.aeval_eq_pow_mul_aeval_add hq (y := u - z) (by linear_combination -hz), add_sub_cancel,
    hu, mul_zero]

/-- **A symmetric Weil polynomial is the Weil lift of its real Weil polynomial.** For `0 < q` this
holds without the Weil condition (`TauCeti.realWeilPolynomial_spec`). -/
theorem IsWeilPolynomial.eq_weilLift_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : P = weilLift (q : ℤ) g (realWeilPolynomial q g P) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    obtain rfl : n = 2 * g := by simpa using hs.natDegree_eq
    rw [realWeilPolynomial_zero_X_pow, weilLift_def,
      Finset.sum_eq_single_of_mem g (Finset.self_mem_range_succ g)
        fun i _ hi ↦ by simp [coeff_X_pow, hi]]
    simp [pow_mul]
  · exact realWeilPolynomial_spec hq hs

/-- Every complex root of the real Weil polynomial of a symmetric Weil polynomial is a real number
in `[-2 √q, 2 √q]`. Unlike `TauCeti.isWeilPolynomial_iff_realWeilPolynomial`, this includes the case
`q = 0`. -/
theorem IsWeilPolynomial.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) {z : ℂ}
    (hz : z ∈ (realWeilPolynomial q g P).aroots ℂ) : z.im = 0 ∧ |z.re| ≤ 2 * √q := by
  rcases q.eq_zero_or_pos with rfl | hq
  · obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.1 hP
    obtain rfl : n = 2 * g := by simpa using hs.natDegree_eq
    obtain rfl : z = 0 := by
      rw [realWeilPolynomial_zero_X_pow] at hz
      exact eq_zero_of_pow_eq_zero (by simpa using (mem_aroots.1 hz).2)
    simp
  · exact (isWeilPolynomial_iff_realWeilPolynomial hq hs hP.monic).1 hP z hz

/-- **The real Weil polynomial of a symmetric Weil polynomial splits over `ℝ`.** -/
theorem IsWeilPolynomial.splits_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) :
    ((realWeilPolynomial q g P).map (algebraMap ℤ ℝ)).Splits := by
  refine splits_of_aeval_ne_zero_of_im_pos fun z hz h0 ↦ hz.ne' ?_
  rw [aeval_map_algebraMap] at h0
  exact (hP.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial hs
    (mem_aroots.2 ⟨(hs.monic_realWeilPolynomial hP.monic).ne_zero, h0⟩)).1

/-- The real Weil polynomial of a symmetric Weil polynomial of genus `g` has `g` real roots, counted
with multiplicity. -/
theorem IsWeilPolynomial.card_aroots_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : ((realWeilPolynomial q g P).aroots ℝ).card = g := by
  rw [aroots_def, ← (hP.splits_realWeilPolynomial hs).natDegree_eq_card_roots,
    (hs.monic_realWeilPolynomial hP.monic).natDegree_map, hs.natDegree_realWeilPolynomial]

/-- The real roots of the real Weil polynomial of a symmetric Weil polynomial have absolute value at
most `2 √q`. -/
theorem IsWeilPolynomial.abs_le_of_mem_aroots_realWeilPolynomial (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) {x : ℝ} (hx : x ∈ (realWeilPolynomial q g P).aroots ℝ) :
    |x| ≤ 2 * √q := by
  obtain ⟨h0, hx⟩ := mem_aroots.1 hx
  simpa using (hP.im_eq_zero_and_abs_re_le_of_mem_aroots_realWeilPolynomial hs (z := x)
    (mem_aroots.2 ⟨h0, by rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx,
      map_zero]⟩)).2

/-- **The Weil lift of a polynomial with roots in `[-2 √q, 2 √q]` is a Weil polynomial.** If
`h ∈ ℤ[X]` is monic and every complex root of `h` is a real number in `[-2 √q, 2 √q]`, then
`weilLift q h.natDegree h` is a Weil `q`-polynomial. -/
theorem isWeilPolynomial_weilLift {h : ℤ[X]} (hh : h.Monic)
    (H : ∀ u ∈ h.aroots ℂ, u.im = 0 ∧ |u.re| ≤ 2 * √q) :
    IsWeilPolynomial q (weilLift (q : ℤ) h.natDegree h) := by
  refine ⟨monic_weilLift hh.coeff_natDegree, fun z hz ↦ ?_⟩
  obtain ⟨-, hz⟩ := mem_aroots.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · -- the constant term `q ^ deg h` of the Weil lift vanishes, so `q = 0`
    rw [← coeff_zero_eq_aeval_zero', coeff_zero_weilLift, hh.coeff_natDegree, mul_one,
      map_eq_zero_iff _ (RingHom.injective_int _)] at hz
    obtain rfl : q = 0 := Nat.cast_eq_zero.1 (pow_eq_zero_iff'.1 hz).1
    simp
  -- `u = z + q / z` is a root of `h`, hence real in `[-2 √q, 2 √q]`
  have hzw : z * (q / z) = algebraMap ℤ ℂ q := by rw [mul_div_cancel₀ _ hz0, map_natCast]
  rw [aeval_weilLift le_rfl hzw] at hz
  obtain ⟨him, hre⟩ := H _ <| mem_aroots.2
    ⟨hh.ne_zero, (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz0)⟩
  exact norm_eq_sqrt_of_im_add_div_eq_zero (Nat.cast_nonneg q) hz0 (by simpa using him)
    (by simpa using hre)

/-- A monic `q`-symmetric Weil `q`-polynomial `P` satisfies `0 ≤ P(1)`. -/
theorem IsWeilPolynomial.eval_one_nonneg {q g : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : 0 ≤ P.eval 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · -- for `q = 0` the polynomial is a power of `X`
    obtain ⟨n, rfl⟩ := isWeilPolynomial_zero_iff_exists_eq_X_pow.mp hP
    simp
  -- `P(1) = h(1 + q)` for the real Weil polynomial `h`, whose roots are at most `2 √q`
  have hm : (realWeilPolynomial q g P).Monic := hs.monic_realWeilPolynomial hP.monic
  have h1 : P.eval 1 = (realWeilPolynomial q g P).eval (1 + q : ℤ) := by
    simpa using hs.aeval_eq_pow_mul_aeval_add (A := ℤ) hq (one_mul _)
  have h2 : 0 ≤ ((realWeilPolynomial q g P).map (Int.castRingHom ℝ)).eval ((1 + q : ℤ) : ℝ) := by
    refine zero_le_eval_of_roots_le_of_leadingCoeff_nonneg (fun y hy ↦ ?_)
      (by simp [(hm.map _).leadingCoeff])
    have hy' : (y : ℂ) ∈ (realWeilPolynomial q g P).aroots ℂ := by
      rw [← aroots_map ℂ ℝ, algebraMap_int_eq, ← Complex.coe_algebraMap]
      exact mem_roots'.2 ⟨((hm.map _).map _).ne_zero, hy.map (algebraMap ℝ ℂ)⟩
    have hbound := ((isWeilPolynomial_iff_realWeilPolynomial hq hs hP.monic).1 hP _ hy').2
    rw [Complex.ofReal_re] at hbound
    have hsqrt : 2 * √(q : ℝ) ≤ 1 + q := by
      simpa [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)] using
        two_mul_le_add_sq (1 : ℝ) (√(q : ℝ))
    push_cast
    exact (le_abs_self y).trans (hbound.trans hsqrt)
  rw [eval_intCast_map, eq_intCast, Int.cast_id] at h2
  rw [h1]
  exact_mod_cast h2

end TauCeti
