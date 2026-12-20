/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# Mean absolute projections of uniform phases

The mean absolute real projection of a uniform complex phase multiplied by `a` is
`(2 / π) * ‖a‖`. Averaging this identity against the modulus of a circular random variable
computes the mean of every absolute real projection. This is the scalar mean used when
comparing large complex sign sums with their angular averages.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory
open scoped Real

namespace TauCeti.Probability

private theorem integral_abs_re_phaseLaw :
    ∫ z : ℂ, |z.re| ∂phaseLaw = 2 / π := by
  rw [phaseLaw_def, integral_map (by fun_prop) (by fun_prop),
    UnitAddCircle.haarAddCircle_eq_volume,
    ← AddCircle.intervalIntegral_preimage 1 0]
  have hfourier (t : ℝ) :
      (AddCircle.fourier 1 (t : AddCircle (1 : ℝ))).re = Real.cos (2 * π * t) := by
    rw [AddCircle.fourier_coe_apply]
    simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
    have hexp : 2 * (π : ℂ) * Complex.I * t =
        ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  simp only [zero_add, hfourier]
  simp_rw [← Real.sin_add_pi_div_two]
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ |Real.sin (t + π / 2)|)
      Real.two_pi_pos.ne', mul_zero, mul_one,
    intervalIntegral.integral_comp_add_right (fun t ↦ |Real.sin t|), zero_add,
    add_comm (2 * π) (π / 2), integral_abs_sin_add_two_pi, smul_eq_mul]
  field_simp
  norm_num

/-- The mean absolute real projection of a uniform complex phase multiplied by `a` is
`(2 / π) * ‖a‖`, including `a = 0`. -/
theorem integral_abs_re_mul_phaseLaw (a : ℂ) :
    ∫ z : ℂ, |(a * z).re| ∂phaseLaw = (2 / π) * ‖a‖ := by
  obtain ⟨c, hc, hca⟩ := RCLike.exists_norm_mul_eq_self a
  have hrot : ∫ z : ℂ, |(c * z).re| ∂phaseLaw = 2 / π := by
    calc
      _ = ∫ z : ℂ, |z.re| ∂phaseLaw.map (c * ·) :=
        (integral_map (by fun_prop) (by fun_prop)).symm
      _ = _ := by rw [phaseLaw_map_const_mul hc, integral_abs_re_phaseLaw]
  calc
    _ = ∫ z : ℂ, ‖a‖ * |(c * z).re| ∂phaseLaw := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by
        dsimp only
        have hfactor : a * z = (‖a‖ : ℂ) * (c * z) :=
          calc
            a * z = (c * (‖a‖ : ℂ)) * z := congrArg (· * z) hca.symm
            _ = _ := by ring
        rw [hfactor, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (norm_nonneg a)]
    _ = _ := by rw [integral_const_mul, hrot]; ring

end TauCeti.Probability
