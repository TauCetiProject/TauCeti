/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.StationaryProcess.Spectral.Measure
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.StationaryProcess.Spectral.Moment

/-!
# The Gaussian spectrum

A stationary family with the autocovariance `C(τ) = exp (-πτ²)` has the spectral density
`ξ ↦ exp (-πξ²)`, the density of the centred Gaussian law of variance `1 / (2π)`. Its second
spectral moment is finite, and `4π² ∫ ξ² exp (-πξ²) dξ = 2π = -C''(0)`: the left side is `4π²` times
the second moment `1 / (2π)` of the Gaussian law (`integral_sq_mul_exp_neg_pi_mul_sq` is the
integral against the density) and the right side is obtained by differentiating `C`. Such families
exist: the exponentials in `L²` of this Gaussian law form one.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Examples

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
  (spectralMeasure_of_autocov_eq_exp_sq hX).trans
    Probability.gaussianReal_zero_inv_two_pi_eq_withDensity

/-- The second moment of the spectral measure of a family with autocovariance `exp (-πτ²)` is
finite. -/
theorem integrable_sq_spectralMeasure_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) := by
  rw [spectralMeasure_of_autocov_eq_exp_sq hX]
  exact (memLp_id_gaussianReal 2).integrable_sq

/-- The second spectral moment of a family with autocovariance `exp (-πτ²)` is `1 / (2π)`, in the
form `4π² ∫ ξ² dμ = 2π`. -/
theorem integral_sq_spectralMeasure_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    4 * π ^ 2 * ∫ ξ, ξ ^ 2 ∂(spectralMeasure X) = 2 * π := by
  rw [spectralMeasure_of_autocov_eq_exp_sq hX, Probability.integral_sq_gaussianReal]
  push_cast [NNReal.coe_real_pi]
  field_simp
  norm_num

/-- The second moment of the spectral density `exp (-πξ²)`, as a Lebesgue integral:
`4π² ∫ ξ² exp (-πξ²) dξ = 2π`. -/
theorem integral_sq_mul_exp_neg_pi_mul_sq :
    4 * π ^ 2 * ∫ ξ : ℝ, ξ ^ 2 * Real.exp (-(π * ξ ^ 2)) = 2 * π := by
  simp_rw [← neg_mul]
  rw [integral_sq_mul_exp_neg_mul_sq, div_self Real.pi_ne_zero, Real.sqrt_one]
  field_simp
  norm_num

/-- The autocovariance `C(τ) = exp (-πτ²)` has `C''(0) = -2π`. -/
theorem iteratedDeriv_two_autocov_zero_of_autocov_eq_exp_sq
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    iteratedDeriv 2 (autocov X) 0 = -(2 * π) := by
  simp_rw [hX, ← neg_mul]
  rw [← iteratedDerivWithin_univ, iteratedDerivWithin_ofReal_comp, iteratedDerivWithin_univ,
    iteratedDeriv_two_exp_neg_mul_sq]
  simp

-- For a stationary family, the value of `C''(0)` gives `4π² ∫ ξ² dμ = 2π` again.
example (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ (Real.exp (-(π * τ ^ 2)) : ℂ)) :
    4 * π ^ 2 * ∫ ξ, ξ ^ 2 ∂(spectralMeasure X) = 2 * π := by
  have hc : ContinuousAt X 0 := by
    rw [← hs.continuousAt_autocov_zero_iff, hX]
    fun_prop
  have h := hs.integral_sq_spectralMeasure hc
    (integrable_sq_spectralMeasure_of_autocov_eq_exp_sq hX)
  rw [iteratedDeriv_two_autocov_zero_of_autocov_eq_exp_sq hX, neg_neg] at h
  exact_mod_cast h

end

end TauCeti.Examples
