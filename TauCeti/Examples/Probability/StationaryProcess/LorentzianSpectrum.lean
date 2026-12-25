/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The Lorentzian spectrum

A stationary family with the exponential autocovariance `C(τ) = σ² exp (-α|τ|)`, `α > 0`, the
autocovariance of an Ornstein–Uhlenbeck process, has the spectral density
`ξ ↦ 2ασ² / (α² + (2πξ)²)` in ordinary frequency, and its periodogram converges to this density at
every frequency. The density has total mass `σ²`; the angular-frequency expression
`2ασ² / (α² + ξ²)`, read as a density in `ξ`, would have mass `2πσ²`. Such families exist: the
exponentials in `L²` of a Cauchy law form one.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped FourierTransform NNReal Topology

namespace TauCeti.Examples

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E} {α σ : ℝ}

private theorem fourier_autocov_of_exp (hα : 0 < α)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (ξ : ℝ) :
    𝓕 (autocov X) ξ = ((2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  have h : autocov X = ((σ ^ 2 : ℝ) : ℂ) • fun τ : ℝ ↦ (Real.exp (-(α * |τ|)) : ℂ) := by
    rw [hX]
    funext τ
    simp
  rw [h, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [Pi.smul_apply, smul_comm _ ((σ ^ 2 : ℝ) : ℂ), integral_smul]
  rw [← Real.fourier_real_eq_integral_exp_smul, fourier_exp_neg_mul_abs hα, smul_eq_mul,
    ← ofReal_mul]
  congr 1
  ring

private theorem integrable_autocov_of_exp (hα : 0 < α)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    Integrable (autocov X) := by
  rw [hX]
  exact ((integrable_exp_neg_mul_abs hα).const_mul _).ofReal

private theorem continuousAt_of_autocov_eq_exp (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) : ContinuousAt X 0 := by
  rw [← hs.continuousAt_autocov_zero_iff, hX]
  fun_prop

/-- The exponential autocovariance `σ² exp (-α|τ|)` has the Lorentzian spectral density
`2ασ² / (α² + (2πξ)²)`. -/
theorem spectralMeasure_of_autocov_eq_exp (hα : 0 < α) (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    spectralMeasure X = volume.withDensity fun ξ ↦
      ENNReal.ofReal (2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2)) := by
  simp_rw [hs.spectralMeasure_eq_withDensity_fourier (continuousAt_of_autocov_eq_exp hs hX)
      (integrable_autocov_of_exp hα hX),
    fourier_autocov_of_exp hα hX, ofReal_re]

/-- The periodogram of a family with autocovariance `σ² exp (-α|τ|)` converges to the Lorentzian
density at every frequency. -/
theorem tendsto_periodogram_of_autocov_eq_exp [CompleteSpace E] (hα : 0 < α)
    (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram X T ξ) atTop
      (𝓝 (2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2))) := by
  have h := hs.tendsto_periodogram (continuousAt_of_autocov_eq_exp hs hX)
    (integrable_autocov_of_exp hα hX) ξ
  rw [fourier_autocov_of_exp hα hX] at h
  exact tendsto_ofReal_iff.1 h

end

/-- The exponentials `ξ ↦ exp (2πitξ)` in `L²` of the Cauchy law of scale `α / (2π)` have
autocovariance `exp (-α|τ|)`. -/
theorem autocov_expLp_cauchyMeasure (α : ℝ≥0) :
    autocov (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) =
      fun τ ↦ (Real.exp (-(α * |τ|)) : ℂ) := by
  funext τ
  have h := Probability.charFun_cauchyMeasure 0 (α / (2 * NNReal.pi)) (2 * π * τ)
  rw [charFun_apply_real] at h
  rw [autocov_def, Measure.inner_expLp_two_pi_mul, sub_zero]
  convert h using 1
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    congr 1
    push_cast
    ring
  · rw [abs_mul, abs_of_pos Real.two_pi_pos]
    push_cast
    congr 1
    field_simp
    simp only [mul_zero, zero_mul, zero_sub, NNReal.coe_real_pi]
    ring

-- The hypotheses of the two theorems above are satisfied by this family, with `σ = 1`.
example {α : ℝ≥0} (hα : 0 < α) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram
      (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) T ξ) atTop
      (𝓝 (2 * α / (α ^ 2 + (2 * π * ξ) ^ 2))) := by
  have hs := (cauchyMeasure 0 (α / (2 * NNReal.pi))).isInnerStationary_expLp
  have hC := autocov_expLp_cauchyMeasure α
  simpa using tendsto_periodogram_of_autocov_eq_exp (σ := 1) (NNReal.coe_pos.2 hα) hs
    (by simpa using hC) ξ

end TauCeti.Examples
