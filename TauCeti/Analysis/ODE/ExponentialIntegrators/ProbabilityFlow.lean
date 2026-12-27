/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.ExponentialIntegrators.LogSNR
public import TauCeti.Probability.ScoreBasedDiffusion.TimeReversal

/-!
# Probability flow in log signal-to-noise time

Write `α = lsnrSignal` and `σ = lsnrNoise`. For the density `p` of the Gaussian noising
`α X + σ Z`, the exact noise prediction is `ε = -σ ∇ log p`, as in
`TauCeti.Probability.noisePrediction_minimizer`. Increasing log signal-to-noise time
decreases the noise. In particular the coefficient of the Laplacian in the Fokker–Planck
equation is negative, equal to `-σ²`.

`hasDerivAt_smoothedDensity_lsnr` proves the pointwise continuity equation
`∂ₜp = -div(p v)` with the velocity `v(t, x) = σ² x - σ ε(t, x)` used by DDIM.
This identifies the probability-flow equation directly from
`TauCeti.Probability.hasDerivAt_smoothedDensity_path`, without moment conditions on the data.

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
    lsnrSignal (log (vpSignal β r / vpNoise β r)) = vpSignal β r := by
  have hc := vpSignal_pos β r
  have hs := vpNoise_pos h
  rw [lsnrSignal_eq_inv_sqrt, exp_neg, two_mul, exp_add, exp_log (div_pos hc hs),
    ← sq]
  rw [div_pow, inv_div, vpNoise_sq h.le]
  have he : 1 + (1 - vpSignal β r ^ 2) / vpSignal β r ^ 2 = (vpSignal β r ^ 2)⁻¹ := by
    field_simp
    ring
  rw [he, sqrt_inv, sqrt_sq hc.le, inv_inv]

/-- The same log signal-to-noise time recovers the noise level. -/
theorem lsnrNoise_log_vpSignal_div_vpNoise (h : 0 < ∫ u in (0 : ℝ)..r, β u) :
    lsnrNoise (log (vpSignal β r / vpNoise β r)) = vpNoise β r := by
  rw [← lsnrSignal_mul_exp_neg, lsnrSignal_log_vpSignal_div_vpNoise h,
    exp_neg, exp_log (div_pos (vpSignal_pos β r) (vpNoise_pos h)), inv_div,
    mul_div_cancel₀ _ (vpSignal_pos β r).ne']

/-! ### Drift, diffusion and the probability-flow field -/

/-- The linear drift coefficient `α′ / α` in log signal-to-noise time. -/
theorem deriv_lsnrSignal_div_lsnrSignal (t : ℝ) :
    deriv lsnrSignal t / lsnrSignal t = lsnrNoise t ^ 2 := by
  rw [(hasDerivAt_lsnrSignal t).deriv, mul_div_cancel_right₀ _ (lsnrSignal_pos t).ne']

/-- The signed diffusion coefficient `G = 2 (σ σ′ - σ² α′ / α)` is `-2 σ²`. -/
theorem lsnr_diffusionCoeff_eq (t : ℝ) :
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
theorem lsnr_probabilityFlow_eq (μ₀ : Measure (EuclideanSpace ℝ ι)) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    (deriv lsnrSignal t / lsnrSignal t) • x -
      ((2 * (lsnrNoise t * deriv lsnrNoise t -
        lsnrNoise t ^ 2 * deriv lsnrSignal t / lsnrSignal t)) / 2) •
          noisyScore μ₀ (lsnrSignal t) (lsnrNoise t) x =
      lsnrNoise t ^ 2 • x - lsnrNoise t • lsnrNoisePrediction μ₀ t x := by
  rw [deriv_lsnrSignal_div_lsnrSignal, lsnr_diffusionCoeff_eq, lsnrNoisePrediction_apply,
    smul_smul]
  congr 2
  ring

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
  refine (hasDerivAt_smoothedDensity_path hα hσ (lsnrSignal_pos t).ne'
    (lsnrNoise_pos t).ne' y).congr_deriv ?_
  have hflux := trace_fderiv_reverseFlux (μ₀ := μ₀) (c := lsnrSignal t)
    (s := lsnrNoise t) (-(deriv lsnrSignal t / lsnrSignal t))
    (-(2 * (lsnrNoise t * deriv lsnrNoise t -
      lsnrNoise t ^ 2 * deriv lsnrSignal t / lsnrSignal t) / 2)) y
  simp only [neg_neg, neg_smul, ← sub_eq_add_neg, lsnr_probabilityFlow_eq] at hflux
  rw [hflux]
  ring

end TauCeti.ExponentialIntegrators
