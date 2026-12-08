/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The real Weil polynomial criterion

For `0 < q`, a monic `q`-symmetric polynomial `P` of genus `g` is a Weil `q`-polynomial exactly
when every complex root of its real Weil polynomial `h_P` is a real number in
`[-2 √q, 2 √q]`. The proof uses `P(z) = z ^ g * h_P(z + q / z)`
(`TauCeti.IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`): a root `z` of `P` gives the root
`z + q / z` of `h_P`, and a root `u` of `h_P` gives the roots of `z ^ 2 - u z + q` as roots of `P`.

## Main statements

* `TauCeti.IsWeilSymmetric.isWeilPolynomial_iff`: for `0 < q` and a monic `q`-symmetric `P` of
  genus `g`, `IsWeilPolynomial q P` holds if and only if every
  `z ∈ (realWeilPolynomial q g P).aroots ℂ` has `z.im = 0` and `|z.re| ≤ 2 * √q`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial ComplexConjugate

variable {q g : ℕ} {P : ℤ[X]}

/-- If `P` is a Weil polynomial, every complex root of `h_P` is real in `[-2 √q, 2 √q]`. -/
private theorem IsWeilSymmetric.im_eq_zero_and_abs_re_le (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) (hW : IsWeilPolynomial q P) {u : ℂ}
    (hu : u ∈ (realWeilPolynomial q g P).aroots ℂ) : u.im = 0 ∧ |u.re| ≤ 2 * √q := by
  obtain ⟨-, hu⟩ := mem_aroots.1 hu
  -- a root `z` of `z ^ 2 - u z + q` is a root of `P`, since `z * (u - z) = q`
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -u) (c := q) one_ne_zero
    (IsAlgClosed.isSquare _)
  have hzw : z * (u - z) = q := by linear_combination -hz
  have hz' : ‖z‖ = √q := hW.norm_eq_of_mem_aroots <| mem_aroots.2 ⟨hW.monic.ne_zero, by
    rw [hP.aeval_eq_pow_mul_aeval_add hq hzw, add_sub_cancel, hu, mul_zero]⟩
  have hnorm : Complex.normSq z = q := by
    rw [← Complex.sq_norm, hz', Real.sq_sqrt (Nat.cast_nonneg _)]
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [Complex.normSq_zero] at hnorm
    exact hq.ne (by exact_mod_cast hnorm)
  -- the other root `u - z = q / z` is `conj z`, so `u = 2 Re z`
  have hu' : u = z + conj z := by
    apply mul_left_cancel₀ hz0
    rw [mul_add, Complex.mul_conj, hnorm]
    linear_combination hzw
  rw [hu', Complex.add_conj, Complex.ofReal_im, Complex.ofReal_re, abs_mul, abs_two, ← hz']
  exact ⟨rfl, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) zero_le_two⟩

/-- If every complex root of `h_P` is real in `[-2 √q, 2 √q]`, every complex root of `P` has
absolute value `√q`. -/
private theorem IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots (hq : 0 < q)
    (hP : IsWeilSymmetric q g P) (hm : P.Monic)
    (H : ∀ u ∈ (realWeilPolynomial q g P).aroots ℂ, u.im = 0 ∧ |u.re| ≤ 2 * √q) {z : ℂ}
    (hz : z ∈ P.aroots ℂ) : ‖z‖ = √q := by
  obtain ⟨-, hz⟩ := mem_aroots.1 hz
  -- `z ≠ 0`, since the constant term of `P` is `q ^ g ≠ 0`
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero', hP.coeff_zero_of_monic hm] at hz
    simp [hq.ne'] at hz
  -- `u = z + q / z` is a root of `h_P`, hence real in `[-2 √q, 2 √q]`
  have hzw : z * (q / z) = q := mul_div_cancel₀ _ hz0
  have hu : z + q / z ∈ (realWeilPolynomial q g P).aroots ℂ := by
    have hm' : P.coeff (2 * g) = 1 := by rw [← hP.natDegree_eq]; exact hm.coeff_natDegree
    refine mem_aroots.2 ⟨(monic_realWeilPolynomial hm').ne_zero, ?_⟩
    rw [hP.aeval_eq_pow_mul_aeval_add hq hzw] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero g hz0)
  obtain ⟨him, hre⟩ := H _ hu
  -- `z` is a root of `X ^ 2 - t X + q` with `t = Re u` and `t ^ 2 ≤ 4 q`
  set t := (z + q / z).re
  have ht : ((t : ℂ)) = z + q / z := Complex.ext rfl (by simp [him])
  have hq' : (2 * √(q : ℝ)) ^ 2 = 4 * q := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  refine norm_eq_sqrt_of_sq_sub_mul_add_eq_zero (t := t) ?_ ?_
  · rw [← hq', ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) hre 2
  · rw [ht, Complex.ofReal_natCast]
    field_simp
    ring

/-- **The real Weil polynomial criterion.** For `0 < q`, a monic `q`-symmetric polynomial `P` of
genus `g` is a Weil `q`-polynomial if and only if every complex root of its real Weil polynomial
is a real number in `[-2 √q, 2 √q]`. -/
theorem IsWeilSymmetric.isWeilPolynomial_iff (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) : IsWeilPolynomial q P ↔
      ∀ z ∈ (realWeilPolynomial q g P).aroots ℂ, z.im = 0 ∧ |z.re| ≤ 2 * √q :=
  ⟨fun hW _ hu ↦ hP.im_eq_zero_and_abs_re_le hq hW hu,
    fun H ↦ ⟨hm, fun _ hz ↦ hP.norm_eq_sqrt_of_mem_aroots hq hm H hz⟩⟩

end TauCeti
