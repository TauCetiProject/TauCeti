/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Analysis.Real.Sqrt

/-!
# The real Weil polynomial criterion

For `0 < q`, a monic `q`-symmetric polynomial `P` of genus `g` is a Weil `q`-polynomial exactly
when every complex root of its real Weil polynomial `h_P` is a real number in
`[-2 √q, 2 √q]`. The roots correspond through `P(z) = z ^ g * h_P(z + q / z)`
(`TauCeti.IsWeilSymmetric.aeval_eq_pow_mul_aeval_add`): for a root `z` of `P`, `z + q / z` is a
root of `h_P`, and for a root `u` of `h_P`, the roots of `z ^ 2 - u z + q` are roots of `P`.

## Main statements

* `TauCeti.norm_eq_sqrt_of_im_add_div_eq_zero`: for `0 ≤ c` and `z ≠ 0`, if `z + c / z` is a real
  number in `[-2 √c, 2 √c]`, then `‖z‖ = √c`.
* `TauCeti.isWeilPolynomial_iff_realWeilPolynomial`: for `0 < q` and a monic `q`-symmetric `P` of
  genus `g`, `IsWeilPolynomial q P` holds if and only if every
  `z ∈ (realWeilPolynomial q g P).aroots ℂ` has `z.im = 0` and `|z.re| ≤ 2 * √q`.
* `TauCeti.IsWeilSymmetric.norm_eq_sqrt_of_mem_aroots`: for `0 < q` and a `q`-symmetric `P` of
  genus `g`, not necessarily monic, if every complex root of `realWeilPolynomial q g P` is real in
  `[-2 √q, 2 √q]`, then every complex root of `P` has absolute value `√q`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- A nonzero complex number `z` such that `z + c / z` is a real number in `[-2 √c, 2 √c]` has
absolute value `√c`, for `0 ≤ c`. -/
theorem norm_eq_sqrt_of_im_add_div_eq_zero {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z ≠ 0)
    (him : (z + c / z).im = 0) (hre : |(z + c / z).re| ≤ 2 * √c) : ‖z‖ = √c := by
  -- `z` is a root of `X ^ 2 - t X + c` with `t = Re (z + c / z)` and `t ^ 2 ≤ 4 c`
  set t := (z + c / z).re
  have ht : (t : ℂ) = z + c / z := Complex.ext (Complex.ofReal_re _) (by simp [him])
  refine norm_eq_sqrt_of_sq_sub_mul_add_eq_zero ((Real.abs_le_two_mul_sqrt_iff hc).1 hre) ?_
  rw [ht]
  field_simp
  ring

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

end TauCeti
