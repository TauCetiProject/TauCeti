/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StationaryProcess.SpectralMeasure
import TauCeti.Probability.StationaryProcess.SpectralMoment

/-!
# The Gaussian spectrum

A stationary family with the autocovariance `C(τ) = exp (-πτ²)` has the spectral density
`ξ ↦ exp (-πξ²)`, the density of the centred Gaussian law of variance `1 / (2π)`. Its second
spectral moment is finite, and `4π² ∫ ξ² exp (-πξ²) dξ = 2π = -C''(0)`: the left side is computed
from the variance of the Gaussian law and the right side by differentiating `C`. Such families
exist: the exponentials in `L²` of this Gaussian law form one.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Examples

/-- The centred Gaussian law of variance `1 / (2π)` has the density `exp (-πξ²)`. -/
theorem gaussianReal_zero_inv_two_pi_eq_withDensity :
    gaussianReal 0 (2 * NNReal.pi)⁻¹ =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (Real.exp (-(π * ξ ^ 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 (inv_ne_zero (mul_ne_zero two_ne_zero NNReal.pi_ne_zero))]
  congr 1 with ξ
  rw [gaussianPDF, gaussianPDFReal]
  push_cast [NNReal.coe_real_pi]
  rw [mul_inv_cancel₀ Real.two_pi_pos.ne', Real.sqrt_one, inv_one, one_mul, sub_zero]
  congr 2
  field_simp

/-- The exponentials `ξ ↦ exp (2πitξ)` in `L²` of the centred Gaussian law of variance `1 / (2π)`
have autocovariance `exp (-πτ²)`. -/
theorem autocov_expLp_gaussianReal :
    autocov (fun t : ℝ ↦ (gaussianReal 0 (2 * NNReal.pi)⁻¹).expLp (2 * π * t)) =
      fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ) := by
  funext τ
  rw [autocov_def, Measure.inner_expLp_expLp, charFun_gaussianReal, ofReal_exp]
  congr 1
  push_cast [NNReal.coe_real_pi]
  field_simp
  ring

/-- The second derivative at `0` of the autocovariance `exp (-πτ²)` is `-2π`. -/
theorem iteratedDeriv_two_exp_neg_pi_mul_sq_zero :
    iteratedDeriv 2 (fun τ : ℝ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) 0 = -(2 * π) := by
  have h1 (τ : ℝ) : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(π * τ ^ 2)))
      (Real.exp (-(π * τ ^ 2)) * -(2 * π * τ)) τ :=
    ((hasDerivAt_pow 2 τ).const_mul π).fun_neg.exp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(π * τ ^ 2)) * -(2 * π * τ)) (-(2 * π)) 0 :=
    ((h1 0).fun_mul (hasDerivAt_const_mul (2 * π)).fun_neg).congr_deriv (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun τ ↦ (h1 τ).ofReal_comp.deriv,
    h2.ofReal_comp.deriv]
  simp

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The spectral measure of a family with autocovariance `exp (-πτ²)` is the centred Gaussian law
of variance `1 / (2π)`. -/
theorem spectralMeasure_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    spectralMeasure X = gaussianReal 0 (2 * NNReal.pi)⁻¹ := by
  rw [spectralMeasure_def, hX, ← autocov_expLp_gaussianReal, ← spectralMeasure_def,
    Measure.spectralMeasure_expLp]

/-- The autocovariance `exp (-πτ²)` has the spectral density `exp (-πξ²)`. -/
theorem spectralMeasure_eq_withDensity_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    spectralMeasure X = volume.withDensity fun ξ ↦ ENNReal.ofReal (Real.exp (-(π * ξ ^ 2))) :=
  (spectralMeasure_of_autocov_eq_exp_sq hX).trans gaussianReal_zero_inv_two_pi_eq_withDensity

/-- The second moment of the spectral measure of a family with autocovariance `exp (-πτ²)` is
finite. -/
theorem integrable_sq_spectralMeasure_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) := by
  rw [spectralMeasure_of_autocov_eq_exp_sq hX]
  exact (memLp_id_gaussianReal 2).integrable_sq

/-- For a stationary family with autocovariance `C(τ) = exp (-πτ²)`, the second derivative
`-C''(0) = 2π` gives the second spectral moment: `4π² ∫ ξ² dμ = 2π`. -/
theorem integral_sq_spectralMeasure_of_autocov_eq_exp_sq (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    4 * π ^ 2 * ∫ ξ, ξ ^ 2 ∂(spectralMeasure X) = 2 * π := by
  have hc : ContinuousAt X 0 := by
    rw [← hs.continuousAt_autocov_zero_iff, hX]
    fun_prop
  have h := hs.integral_sq_spectralMeasure hc
    (integrable_sq_spectralMeasure_of_autocov_eq_exp_sq hX)
  rw [hX, iteratedDeriv_two_exp_neg_pi_mul_sq_zero, neg_neg] at h
  exact_mod_cast h

end

-- The same value, computed from the variance of the Gaussian law instead of from `C''(0)`.
example : 4 * π ^ 2 * ∫ ξ : ℝ, ξ ^ 2 * Real.exp (-(π * ξ ^ 2)) = 2 * π := by
  have hvar := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 (2 * NNReal.pi)⁻¹)
    aemeasurable_id (by simp)
  rw [variance_id_gaussianReal, gaussianReal_zero_inv_two_pi_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)] at hvar
  simp only [Real.exp_nonneg, ENNReal.toReal_ofReal, id_eq, smul_eq_mul, mul_comm (Real.exp _)]
    at hvar
  rw [← hvar]
  push_cast [NNReal.coe_real_pi]
  field_simp
  norm_num

end TauCeti.Examples
