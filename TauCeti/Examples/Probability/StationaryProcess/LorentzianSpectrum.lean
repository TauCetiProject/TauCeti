/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.StationaryProcess.Spectral.Moment

/-!
# The Lorentzian spectrum

A stationary family with the exponential autocovariance `C(τ) = σ² exp (-α|τ|)`, `α > 0`, the
autocovariance of an Ornstein–Uhlenbeck process, has the spectral density
`ξ ↦ 2ασ² / (α² + (2πξ)²)` in ordinary frequency, and its periodogram converges to this density at
every frequency. The density has total mass `σ²`; the angular-frequency expression
`2ασ² / (α² + ξ²)`, read as a density in `ξ`, would have mass `2πσ²`. Such families exist: the
exponentials in `L²` of a Cauchy law form one.

For `σ ≠ 0` the second moment of this spectrum is infinite, and the family is differentiable at no
time. For `σ = 0` it is the zero family.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped FourierTransform NNReal Topology

namespace TauCeti.Examples

/-- The exponentials `ξ ↦ exp (2πitξ)` in `L²` of the Cauchy law of scale `α / (2π)` have
autocovariance `exp (-α|τ|)`. -/
theorem autocov_expLp_cauchyMeasure (α : ℝ≥0) :
    autocov (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) =
      fun τ ↦ (Real.exp (-(α * |τ|)) : ℂ) := by
  funext τ
  rw [autocov_def, Measure.inner_expLp_expLp, Probability.charFun_cauchyMeasure]
  simp only [mul_zero, zero_mul, sub_zero, zero_sub, ofReal_zero]
  rw [abs_mul, abs_of_pos Real.two_pi_pos, ofReal_exp]
  congr 1
  push_cast [NNReal.coe_real_pi]
  field_simp

/-- For `α ≥ 0`, the spectral measure of a family with autocovariance `σ² exp (-α|τ|)` is `σ²` times
the Cauchy law of scale `α / (2π)`. -/
theorem spectralMeasure_eq_smul_cauchyMeasure_of_autocov_eq_exp {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E} {α : ℝ≥0} {σ : ℝ}
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    spectralMeasure X = ENNReal.ofReal (σ ^ 2) • cauchyMeasure 0 (α / (2 * NNReal.pi)) := by
  simp_rw [spectralMeasure_def, hX, ofReal_mul]
  rw [bochnerMeasure_const_mul _ (sq_nonneg σ),
    ← (cauchyMeasure 0 (α / (2 * NNReal.pi))).spectralMeasure_expLp, spectralMeasure_def,
    autocov_expLp_cauchyMeasure]

/-- The exponential autocovariance `σ² exp (-α|τ|)`, `α > 0`, has the Lorentzian spectral density
`2ασ² / (α² + (2πξ)²)`. -/
theorem spectralMeasure_of_autocov_eq_exp {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : ℝ → E} {α σ : ℝ} (hα : 0 < α)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    spectralMeasure X = volume.withDensity fun ξ ↦
      ENNReal.ofReal (2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2)) := by
  lift α to ℝ≥0 using hα.le
  rw [spectralMeasure_eq_smul_cauchyMeasure_of_autocov_eq_exp hX,
    cauchyMeasure_of_scale_ne_zero 0
      (div_ne_zero (NNReal.coe_pos.1 hα).ne' (mul_ne_zero two_ne_zero NNReal.pi_ne_zero)),
    ← withDensity_smul _ (measurable_cauchyPDF _ _)]
  congr 1 with ξ
  rw [Pi.smul_apply, smul_eq_mul, cauchyPDF_def, ← ENNReal.ofReal_mul (sq_nonneg σ),
    cauchyPDFReal_def]
  congr 1
  push_cast [NNReal.coe_real_pi]
  field_simp
  ring

/-- For `α > 0`, the spectral measure of a family with autocovariance `σ² exp (-α|τ|)` has a finite
second moment if and only if `σ = 0`. -/
theorem integrable_sq_spectralMeasure_iff_of_autocov_eq_exp {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : ℝ → E} {α σ : ℝ} (hα : 0 < α)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) ↔ σ = 0 := by
  lift α to ℝ≥0 using hα.le
  have hμ := spectralMeasure_eq_smul_cauchyMeasure_of_autocov_eq_exp hX
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [hμ, h]⟩
  by_contra hσ
  rw [hμ, integrable_smul_measure (by simpa using hσ) ENNReal.ofReal_ne_top] at h
  exact Probability.not_integrable_pow_cauchyMeasure 0
    (div_ne_zero (NNReal.coe_pos.1 hα).ne' (mul_ne_zero two_ne_zero NNReal.pi_ne_zero))
    two_pos h

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E} {α σ : ℝ}

private theorem fourier_autocov_of_exp (hα : 0 < α)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (ξ : ℝ) :
    𝓕 (autocov X) ξ = ((2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2) : ℝ) : ℂ) := by
  have h : autocov X = ((σ ^ 2 : ℝ) : ℂ) • fun τ : ℝ ↦ (Real.exp (-(α * |τ|)) : ℂ) := by
    funext τ
    simp [hX]
  rw [h, Real.fourier_const_smul, Pi.smul_apply, fourier_exp_neg_mul_abs hα, smul_eq_mul,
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

/-- The periodogram of a family with autocovariance `σ² exp (-α|τ|)` converges to the Lorentzian
density at every frequency. -/
theorem tendsto_periodogram_of_autocov_eq_exp [CompleteSpace E] (hα : 0 < α)
    (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram X T ξ) atTop
      (𝓝 (2 * α * σ ^ 2 / (α ^ 2 + (2 * π * ξ) ^ 2))) := by
  simpa only [fourier_autocov_of_exp hα hX, ofReal_re] using
    hs.tendsto_periodogram (continuousAt_of_autocov_eq_exp hs hX)
      (integrable_autocov_of_exp hα hX) ξ

/-- For `α > 0`, a stationary family with autocovariance `σ² exp (-α|τ|)` is differentiable at a
time `t` if and only if `σ = 0`, in which case it is the zero family
(`TauCeti.IsInnerStationary.autocov_zero_eq_zero_iff`). -/
theorem differentiableAt_iff_of_autocov_eq_exp (hα : 0 < α) (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (t : ℝ) :
    DifferentiableAt ℝ X t ↔ σ = 0 := by
  have hc := continuousAt_of_autocov_eq_exp hs hX
  refine ⟨fun h ↦ (integrable_sq_spectralMeasure_iff_of_autocov_eq_exp hα hX).1
    ((hs.integrable_sq_spectralMeasure_iff_isBigO_sub hc t).2 h.isBigO_sub), fun hσ ↦ ?_⟩
  have hzero : X = 0 := hs.autocov_zero_eq_zero_iff.1 (by rw [hX]; simp [hσ])
  simp [hzero]

end

-- The exponentials in `L²` of the Cauchy law (`autocov_expLp_cauchyMeasure`) satisfy the hypotheses
-- of the theorems above, with `σ = 1`: their periodogram converges to the Lorentzian density.
example {α : ℝ≥0} (hα : 0 < α) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram
      (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) T ξ) atTop
      (𝓝 (2 * α / (α ^ 2 + (2 * π * ξ) ^ 2))) := by
  have hs := (cauchyMeasure 0 (α / (2 * NNReal.pi))).isInnerStationary_expLp
  have hC := autocov_expLp_cauchyMeasure α
  simpa using tendsto_periodogram_of_autocov_eq_exp (σ := 1) (NNReal.coe_pos.2 hα) hs
    (by simpa using hC) ξ

-- The exponentials in `L²` of the Cauchy law are differentiable at no time.
example {α : ℝ≥0} (hα : 0 < α) (t : ℝ) :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) t := by
  have hs := (cauchyMeasure 0 (α / (2 * NNReal.pi))).isInnerStationary_expLp
  exact fun h ↦ one_ne_zero ((differentiableAt_iff_of_autocov_eq_exp (σ := 1)
    (NNReal.coe_pos.2 hα) hs (by simpa using autocov_expLp_cauchyMeasure α) t).1 h)

end TauCeti.Examples
