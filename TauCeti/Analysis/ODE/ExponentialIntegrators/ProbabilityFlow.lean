/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.LogSNR
public import TauCeti.Probability.ScoreBasedDiffusion.ExactVelocity
public import TauCeti.Probability.ScoreBasedDiffusion.FokkerPlanck

/-!
# Probability flow in log signal-to-noise time

Write `α = lsnrSignal` and `σ = lsnrNoise`. For the density `p` of the Gaussian noising
`α X + σ Z`, the exact noise prediction is `ε = -σ ∇ log p`, as in
`TauCeti.Probability.noisePrediction_minimizer`. Increasing log signal-to-noise time
decreases the noise. In particular the coefficient of the Laplacian in the Fokker–Planck
equation is negative, equal to `-σ²`.

`hasDerivAt_smoothedDensity_lsnr` proves the pointwise continuity equation
`∂ₜp = -div(p v)` with the velocity `v(t, x) = σ² x - σ ε(t, x)` used by DDIM.
It specializes `TauCeti.Probability.hasDerivAt_smoothedDensity_path_neg_trace` without
moment conditions on the data. For a nonzero finite data measure,
`exactVelocity_lsnrSignal_lsnrNoise` identifies this field with `TauCeti.Probability.exactVelocity`
in denoiser form.

## References

* Y. Song et al., *Score-Based Generative Modeling through Stochastic Differential Equations*
  (2021), §4.3 and Appendix D.1, equations (35)–(37).
* C. Lu et al., *DPM-Solver: A Fast ODE Solver for Diffusion Probabilistic Model Sampling in
  Around 10 Steps* (2022), §§2.2 and 3.1.
-/

public section

noncomputable section

open MeasureTheory Real

namespace TauCeti.ExponentialIntegrators

open TauCeti.Probability

/-! ### Recovering the levels of a variance-preserving path -/

variable {β : ℝ → ℝ} {r : ℝ}

/-- At a time of positive accumulated noise, the log signal-to-noise parametrization
recovers the signal level of the variance-preserving path. -/
theorem lsnrSignal_log_vpSignal_div_vpNoise (h : 0 < ∫ u in (0 : ℝ)..r, β u) :
    lsnrSignal (log (vpSignal β r / vpNoise β r)) = vpSignal β r :=
  lsnrSignal_log_div (vpSignal_pos β r) (vpNoise_pos h) (by rw [vpNoise_sq h.le, add_sub_cancel])

/-- The same log signal-to-noise time recovers the noise level. -/
theorem lsnrNoise_log_vpSignal_div_vpNoise (h : 0 < ∫ u in (0 : ℝ)..r, β u) :
    lsnrNoise (log (vpSignal β r / vpNoise β r)) = vpNoise β r :=
  lsnrNoise_log_div (vpSignal_pos β r) (vpNoise_pos h) (by rw [vpNoise_sq h.le, add_sub_cancel])

/-! ### Drift, diffusion and the probability-flow field -/

/-- The linear drift coefficient `α′ / α` in log signal-to-noise time. -/
theorem deriv_lsnrSignal_div_lsnrSignal (t : ℝ) :
    deriv lsnrSignal t / lsnrSignal t = lsnrNoise t ^ 2 := by
  rw [(hasDerivAt_lsnrSignal t).deriv, mul_div_cancel_right₀ _ (lsnrSignal_pos t).ne']

/-- The signed diffusion coefficient `G = 2 (σ σ′ - σ² α′ / α)` is `-2 σ²`. -/
theorem two_mul_lsnrNoise_mul_deriv_sub_eq (t : ℝ) :
    2 * (lsnrNoise t * deriv lsnrNoise t -
      lsnrNoise t ^ 2 * deriv lsnrSignal t / lsnrSignal t) = -2 * lsnrNoise t ^ 2 := by
  rw [mul_div_assoc, deriv_lsnrSignal_div_lsnrSignal, (hasDerivAt_lsnrNoise t).deriv]
  linear_combination -2 * lsnrNoise t ^ 2 * lsnrSignal_sq_add_lsnrNoise_sq t

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact noise predictor at log signal-to-noise time `t` for data law `μ₀`.
It is the negative score scaled by the noise level. -/
def lsnrNoisePrediction (μ₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  -lsnrNoise t • noisyScore μ₀ (lsnrSignal t) (lsnrNoise t)

theorem lsnrNoisePrediction_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ) :
    lsnrNoisePrediction μ₀ t = -lsnrNoise t • noisyScore μ₀ (lsnrSignal t) (lsnrNoise t) :=
  (rfl)

theorem lsnrNoisePrediction_apply (μ₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    lsnrNoisePrediction μ₀ t x = -lsnrNoise t • noisyScore μ₀ (lsnrSignal t) (lsnrNoise t) x :=
  (rfl)

@[simp]
theorem lsnrNoisePrediction_zero (t : ℝ) :
    lsnrNoisePrediction (0 : Measure (EuclideanSpace ℝ ι)) t = 0 := by
  simp [lsnrNoisePrediction_def]

/-- The probability-flow field `a x - (G/2) ∇ log p` in noise-prediction form. -/
theorem smul_sub_smul_noisyScore_eq_smul_sub_smul_lsnrNoisePrediction
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    (deriv lsnrSignal t / lsnrSignal t) • x -
      (lsnrNoise t * deriv lsnrNoise t -
        lsnrNoise t ^ 2 * deriv lsnrSignal t / lsnrSignal t) •
          noisyScore μ₀ (lsnrSignal t) (lsnrNoise t) x =
      lsnrNoise t ^ 2 • x - lsnrNoise t • lsnrNoisePrediction μ₀ t x := by
  rw [deriv_lsnrSignal_div_lsnrSignal, lsnrNoisePrediction_apply, smul_smul]
  congr 2
  linear_combination two_mul_lsnrNoise_mul_deriv_sub_eq t / 2

/-- For nonzero finite data the exact velocity in denoiser form agrees with the DDIM
velocity in noise-prediction form. -/
theorem exactVelocity_lsnrSignal_lsnrNoise {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] [NeZero μ₀] (t : ℝ) (x : EuclideanSpace ℝ ι) :
    exactVelocity μ₀ lsnrSignal lsnrNoise t x =
      lsnrNoise t ^ 2 • x - lsnrNoise t • lsnrNoisePrediction μ₀ t x := by
  have hs := (lsnrNoise_pos t).ne'
  rw [exactVelocity_def, (hasDerivAt_lsnrSignal t).deriv, (hasDerivAt_lsnrNoise t).deriv,
    mul_div_assoc, neg_div, mul_div_cancel_right₀ _ hs]
  rw [lsnrNoisePrediction_apply, noisyScore_eq_denoiser hs, neg_smul (lsnrNoise t), smul_neg,
    smul_smul, ← sq, smul_inv_smul₀ (pow_ne_zero 2 hs)]
  rw [eq_sub_of_add_eq (lsnrSignal_sq_add_lsnrNoise_sq t)]
  module

/-- **The probability-flow equation in log signal-to-noise time.** For any finite data
measure the smoothed density satisfies the classical continuity equation with velocity
`σ² x - σ ε(t, x)` for the exact noise predictor. Divergence is the trace of the spatial
derivative of the flux. -/
theorem hasDerivAt_smoothedDensity_lsnr {μ₀ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ₀] (t : ℝ) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun u ↦ smoothedDensity μ₀ (lsnrSignal u) (lsnrNoise u) y)
      (-LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ (fun x ↦ smoothedDensity μ₀ (lsnrSignal t) (lsnrNoise t) x •
          (lsnrNoise t ^ 2 • x - lsnrNoise t • lsnrNoisePrediction μ₀ t x)) y).toLinearMap) t := by
  have hα := (hasDerivAt_lsnrSignal t).differentiableAt.hasDerivAt
  have hσ := (hasDerivAt_lsnrNoise t).differentiableAt.hasDerivAt
  simpa only [smul_sub_smul_noisyScore_eq_smul_sub_smul_lsnrNoisePrediction] using
    hasDerivAt_smoothedDensity_path_neg_trace (μ₀ := μ₀) hα hσ
      (lsnrSignal_pos t).ne' (lsnrNoise_pos t).ne' y

end TauCeti.ExponentialIntegrators
