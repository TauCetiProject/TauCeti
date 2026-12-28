/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.StationaryProcess.SpectralMoment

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
  simpa only [fourier_autocov_of_exp hα hX, ofReal_re] using
    hs.tendsto_periodogram (continuousAt_of_autocov_eq_exp hs hX)
      (integrable_autocov_of_exp hα hX) ξ

/-- The spectral measure of a family with autocovariance `σ² exp (-α|τ|)` has a finite second moment
if and only if `σ = 0`. -/
theorem integrable_sq_spectralMeasure_iff_of_autocov_eq_exp (hα : 0 < α)
    (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) ↔ σ = 0 := by
  rw [hs.integrable_sq_spectralMeasure_iff_contDiff_autocov (continuousAt_of_autocov_eq_exp hs hX),
    hX]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [h] using contDiff_const⟩
  by_contra hσ
  -- Otherwise `|τ| = -log (exp (-α|τ|)) / α` would be differentiable at `0`.
  have hre : DifferentiableAt ℝ (fun τ : ℝ ↦ σ ^ 2 * Real.exp (-(α * |τ|))) 0 := by
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using
      reCLM.differentiableAt.comp (0 : ℝ) (h.differentiable two_ne_zero 0)
  have hlog := ((hre.const_mul (σ ^ 2)⁻¹).log (by positivity)).const_mul (-α⁻¹)
  refine not_differentiableAt_abs_zero (hlog.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_))
  simp only [inv_mul_cancel_left₀ (pow_ne_zero 2 hσ), Real.log_exp]
  field_simp

/-- A family with autocovariance `σ² exp (-α|τ|)` is differentiable at a time `t` if and only if
`σ = 0`, in which case it is the zero family. -/
theorem differentiableAt_iff_of_autocov_eq_exp (hα : 0 < α) (hs : IsInnerStationary ℂ X)
    (hX : autocov X = fun τ ↦ ((σ ^ 2 * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) (t : ℝ) :
    DifferentiableAt ℝ X t ↔ σ = 0 := by
  have hc := continuousAt_of_autocov_eq_exp hs hX
  refine ⟨fun h ↦ (integrable_sq_spectralMeasure_iff_of_autocov_eq_exp hα hs hX).1
    ((hs.integrable_sq_spectralMeasure_iff_isBigO_sub hc t).2 h.isBigO_sub), fun hσ ↦ ?_⟩
  have h0 : ‖X 0‖ = 0 := by simpa [hσ, autocov_zero] using congrFun hX 0
  have hzero : X = 0 := funext fun s ↦ norm_eq_zero.1 ((hs.norm_apply_eq s).trans h0)
  simp [hzero]

end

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

-- The hypotheses of the two theorems above are satisfied by this family, with `σ = 1`.
example {α : ℝ≥0} (hα : 0 < α) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram
      (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) T ξ) atTop
      (𝓝 (2 * α / (α ^ 2 + (2 * π * ξ) ^ 2))) := by
  have hs := (cauchyMeasure 0 (α / (2 * NNReal.pi))).isInnerStationary_expLp
  have hC := autocov_expLp_cauchyMeasure α
  simpa using tendsto_periodogram_of_autocov_eq_exp (σ := 1) (NNReal.coe_pos.2 hα) hs
    (by simpa using hC) ξ

-- This family is differentiable at no time.
example {α : ℝ≥0} (hα : 0 < α) (t : ℝ) :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ (cauchyMeasure 0 (α / (2 * NNReal.pi))).expLp (2 * π * t)) t := by
  have hs := (cauchyMeasure 0 (α / (2 * NNReal.pi))).isInnerStationary_expLp
  exact fun h ↦ one_ne_zero ((differentiableAt_iff_of_autocov_eq_exp (σ := 1)
    (NNReal.coe_pos.2 hα) hs (by simpa using autocov_expLp_cauchyMeasure α) t).1 h)

end TauCeti.Examples
