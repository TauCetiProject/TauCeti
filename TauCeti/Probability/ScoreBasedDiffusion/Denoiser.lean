/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Integral
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The denoiser and the pointwise Tweedie formulas

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι`, let `Z` be an independent standard Gaussian vector
and observe `Y = c • X + s • Z` with `s ≠ 0`. Given the observation `y`, the posterior law of `X`
is the probability measure with density `x ↦ φ_{s²}(y - c • x) / p(y)` with respect to `μ₀`, where
`φ_{s²}` is the density of `N(0, s² • 1)` and `p = smoothedDensity μ₀ c s` is the density of `Y`.
This file defines `gaussianPosteriorMeasure`, its mean and its covariance,

* the *denoiser* `m(y) = p(y)⁻¹ ∫ φ_{s²}(y - c • x) x dμ₀(x)`, and
* the *posterior covariance* `Σ(y) = p(y)⁻¹ ∫ φ_{s²}(y - c • x) (x - m(y)) ⊗ (x - m(y)) dμ₀(x)`,

with `u ⊗ u` the rank-one operator `w ↦ ⟪u, w⟫ • u`, and expresses the score `∇ log p` and its
derivative through them:

* (first order, Tweedie's formula) `∇ log p(y) = (c m(y) - y) / s²`;
* (second order) the derivative of `∇ log p` at `y` is `((c² / s²) Σ(y) - 1) / s²`.

Both formulas hold at every point, for every finite nonzero data law `μ₀` and every signal level
`c`, with no moment assumption: the integrals defining `m` and `Σ` converge absolutely when `c ≠ 0`
because `‖z‖² φ_{s²}(z)` is bounded, and for `c = 0` they enter the formulas multiplied by `c`.
Since `Σ(y)` is a positive operator, the derivative of the score is bounded below by `-1 / s²` as
a quadratic form, which is the second-order condition for `y ↦ log p(y) + ‖y‖² / (2 s²)` to be
convex.

Besides point masses, two data laws have closed forms. For a Gaussian law `N(m, S)` the
denoiser `m + c S (c² S + s² • 1)⁻¹ (y - c • m)` is affine in the observation and the posterior
covariance `s² S (c² S + s² • 1)⁻¹` does not depend on it. For the symmetric two-point law
`(δ_{x₀} + δ_{-x₀}) / 2` the denoiser is `tanh (c ⟪x₀, y⟫ / s²) • x₀` and the posterior covariance
is `cosh (c ⟪x₀, y⟫ / s²)⁻² • (x₀ ⊗ x₀)`.

## Main definitions

* `TauCeti.Probability.gaussianPosteriorMeasure μ₀ c s y`: the data measure reweighted by
  `φ_{s²}(y - c • x) / p(y)`.
* `TauCeti.Probability.denoiser μ₀ c s y`: the posterior mean `m(y)`.
* `TauCeti.Probability.posteriorCov μ₀ c s y`: the posterior covariance `Σ(y)`.

## Main results

* `TauCeti.Probability.noisyScore_eq_denoiser`: Tweedie's formula `∇ log p = (c m - y) / s²`.
* `Measurable.denoiser` and `Measurable.noisyScore`: the denoiser and the score are jointly
  measurable in the signal level, the noise level and the observation.
* `TauCeti.Probability.isPositive_posteriorCov`: the posterior covariance is a positive operator.
* `TauCeti.Probability.hasFDerivAt_noisyScore`: the second-order Tweedie formula.
* `TauCeti.Probability.hasFDerivAt_denoiser`: the derivative of the denoiser is `(c / s²) Σ(y)`.
* `TauCeti.Probability.le_inner_fderiv_noisyScore`: the derivative of the score is at least
  `-1 / s²` as a quadratic form.
* `TauCeti.Probability.norm_noisyScore_le_of_ae_norm_le` and
  `TauCeti.Probability.inner_fderiv_noisyScore_le_of_ae_norm_le`: bounds on the score norm and
  the quadratic form of its derivative when the data lie in a ball.
* `TauCeti.Probability.lipschitzWith_noisyScore_of_ae_norm_le`: the global score Lipschitz bound.
* `TauCeti.Probability.denoiser_multivariateGaussian` and
  `TauCeti.Probability.posteriorCov_multivariateGaussian`: the posterior mean and covariance of a
  Gaussian data law.
* `TauCeti.Probability.denoiser_zero_signal` and `TauCeti.Probability.posteriorCov_zero_signal`:
  at signal level `0` the posterior mean and covariance are those of the normalized data measure.
* `TauCeti.Probability.smoothedDensity_smul_dirac_add_dirac_neg`: the smoothed density of a
  symmetric two-point law.
* `TauCeti.Probability.denoiser_smul_dirac_add_dirac_neg`,
  `TauCeti.Probability.posteriorCov_smul_dirac_add_dirac_neg` and
  `TauCeti.Probability.noisyScore_smul_dirac_add_dirac_neg`: the posterior mean, the posterior
  covariance and the score of a symmetric two-point law.

## References

* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  1602–1614, equation (1.3), for the first-order formula; the same paper expresses the posterior
  variance through the second derivative of `log p` in dimension one.
* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §2.3.3,
  equations (2.113)–(2.117), for the posterior law of a Gaussian prior under a linear Gaussian
  observation.
* S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. Zhang,
  *Sampling is as easy as learning the score: theory for diffusion models with minimal data
  assumptions*, ICLR (2023), Appendix B, proof of Lemma 20.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data measure reweighted by the Gaussian likelihood divided by the smoothed density
at `y`. It is a probability measure when the normalizing density is positive. -/
def gaussianPosteriorMeasure
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :=
  μ₀.withDensity fun x ↦ ENNReal.ofReal
    (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) / smoothedDensity μ₀ c s y)

/-- The Gaussian posterior measure is the data measure with the normalized likelihood as
density. -/
theorem gaussianPosteriorMeasure_eq_withDensity
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianPosteriorMeasure μ₀ c s y = μ₀.withDensity fun x ↦ ENNReal.ofReal
      (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) / smoothedDensity μ₀ c s y) :=
  (rfl)

/-- Reweighting the zero data measure gives the zero posterior measure. -/
@[simp]
theorem gaussianPosteriorMeasure_zero (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    gaussianPosteriorMeasure 0 c s y = 0 := by
  rw [gaussianPosteriorMeasure_eq_withDensity, withDensity_zero_left]

variable {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ} {y : EuclideanSpace ℝ ι}

/-- The Gaussian posterior measure is absolutely continuous with respect to the data measure. -/
theorem gaussianPosteriorMeasure_absolutelyContinuous : gaussianPosteriorMeasure μ₀ c s y ≪ μ₀ := by
  rw [gaussianPosteriorMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- The normalized Gaussian likelihood has unit mass if the smoothed density is positive. -/
theorem isProbabilityMeasure_gaussianPosteriorMeasure (hp : 0 < smoothedDensity μ₀ c s y) :
    IsProbabilityMeasure (gaussianPosteriorMeasure μ₀ c s y) := by
  have hk : Integrable (fun x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) μ₀ :=
    .of_integral_ne_zero (smoothedDensity_apply μ₀ c s y ▸ hp.ne')
  have hmass :
      (∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
        smoothedDensity μ₀ c s y ∂μ₀) = 1 := by
    rw [integral_div, ← smoothedDensity_apply, div_self hp.ne']
  have hmassENN :
      (∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
        smoothedDensity μ₀ c s y) ∂μ₀) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hk.div_const _)
      (.of_forall fun _ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) hp.le),
      hmass, ENNReal.ofReal_one]
  refine ⟨?_⟩
  rwa [gaussianPosteriorMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

/-- The Gaussian posterior is finite: it is zero when the smoothed density vanishes and
has unit mass otherwise. -/
instance isFiniteMeasure_gaussianPosteriorMeasure :
    IsFiniteMeasure (gaussianPosteriorMeasure μ₀ c s y) := by
  rcases (smoothedDensity_nonneg μ₀ c s y).eq_or_lt with hp | hp
  · simpa [gaussianPosteriorMeasure_eq_withDensity, ← hp, ← Pi.zero_def] using
      (inferInstance : IsFiniteMeasure (0 : Measure (EuclideanSpace ℝ ι)))
  · have := isProbabilityMeasure_gaussianPosteriorMeasure hp
    infer_instance

/-- Integrating against the Gaussian posterior is integrating against the likelihood weight and
scaling by the inverse smoothed density; no integrability assumption on `g` is needed. -/
theorem integral_gaussianPosteriorMeasure
    (μ₀ : Measure (EuclideanSpace ℝ ι)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ ι → F) :
    ∫ x, g x ∂(gaussianPosteriorMeasure μ₀ c s y) = (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • g x ∂μ₀ := by
  rw [gaussianPosteriorMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
    (smoothedDensity_nonneg _ _ _ _)), div_eq_inv_mul, mul_smul]

/-- The **denoiser** `p(y)⁻¹ ∫ φ_{s²}(y - c • x) x dμ₀(x)`. For a finite nonzero `μ₀` and
`s ≠ 0` it is the mean of the posterior law of `X` given the observation `c • X + s • Z = y`, for
`X` with law `μ₀` and an independent standard Gaussian vector `Z`, whenever `c ≠ 0` or `μ₀` has a
first moment. Otherwise (`c = 0` and no first moment) the integral diverges and the denoiser is
`0`, Bochner's value for a non-integrable integrand. -/
def denoiser (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (smoothedDensity μ₀ c s y)⁻¹ •
    ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • x ∂μ₀

/-- The **posterior covariance** `p(y)⁻¹ ∫ φ_{s²}(y - c • x) (x - m) ⊗ (x - m) dμ₀(x)`, where
`m = denoiser μ₀ c s y` and `u ⊗ u = rankOne ℝ u u` is the operator `w ↦ ⟪u, w⟫ • u`. For a finite
nonzero `μ₀` and `s ≠ 0` it is the covariance operator of the posterior law of `X` given the
observation `c • X + s • Z = y` whenever `c ≠ 0` or `μ₀` has a second moment. Otherwise (`c = 0`
and no second moment) the integral diverges and the value is `0`, Bochner's value for a
non-integrable integrand. -/
def posteriorCov (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (smoothedDensity μ₀ c s y)⁻¹ •
    ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
      rankOne ℝ (x - denoiser μ₀ c s y) (x - denoiser μ₀ c s y) ∂μ₀

/-- The defining formula of the denoiser. -/
theorem denoiser_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    denoiser μ₀ c s y = (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • x ∂μ₀ :=
  (rfl)

/-- The defining formula of the posterior covariance. -/
theorem posteriorCov_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    posteriorCov μ₀ c s y = (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
        rankOne ℝ (x - denoiser μ₀ c s y) (x - denoiser μ₀ c s y) ∂μ₀ :=
  (rfl)

/-- The Gaussian posterior mean is the denoiser. -/
@[simp] theorem integral_id_gaussianPosteriorMeasure
    {μ₀ : Measure (EuclideanSpace ℝ ι)} {y : EuclideanSpace ℝ ι} :
    ∫ x, x ∂(gaussianPosteriorMeasure μ₀ c s y) = denoiser μ₀ c s y := by
  rw [integral_gaussianPosteriorMeasure, denoiser_def]

/-- The Gaussian posterior integral of the rank-one operator centered at the denoiser is the
posterior covariance. -/
@[simp↓] theorem integral_rankOne_sub_denoiser_gaussianPosteriorMeasure
    {μ₀ : Measure (EuclideanSpace ℝ ι)} {y : EuclideanSpace ℝ ι} :
    ∫ x, rankOne ℝ (x - denoiser μ₀ c s y) (x - denoiser μ₀ c s y)
      ∂(gaussianPosteriorMeasure μ₀ c s y) = posteriorCov μ₀ c s y := by
  rw [integral_gaussianPosteriorMeasure, posteriorCov_def]

/-- The denoiser is jointly measurable in the signal level, the noise level and the observation,
for every s-finite data measure: `a ↦ denoiser μ₀ (c a) (s a) (y a)` is measurable for measurable
families `c a`, `s a` and `y a`. -/
@[fun_prop]
theorem _root_.Measurable.denoiser [SFinite μ₀] {α : Type*} [MeasurableSpace α]
    {c s : α → ℝ} {y : α → EuclideanSpace ℝ ι} (hc : Measurable c) (hs : Measurable s)
    (hy : Measurable y) : Measurable fun a ↦ denoiser μ₀ (c a) (s a) (y a) := by
  simp_rw [denoiser_def]
  have h : Measurable fun q : α × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal 0 (s q.1 ^ 2 • 1) (y q.1 - c q.1 • q.2) • q.2 :=
    ((EuclideanSpace.measurable_multivariateGaussianPDFReal_smul 0 1).comp
      (f := fun q : α × EuclideanSpace ℝ ι ↦ (s q.1 ^ 2, y q.1 - c q.1 • q.2))
      (by fun_prop)).smul measurable_snd
  exact (hc.smoothedDensity hs hy).inv.smul
    (h.stronglyMeasurable.integral_prod_right' (ν := μ₀)).measurable

/-- The denoiser is measurable, for every signal and noise level. -/
@[fun_prop]
theorem measurable_denoiser (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c s : ℝ) :
    Measurable (denoiser μ₀ c s) :=
  measurable_const.denoiser measurable_const measurable_id

/-! ### Moments of the noise -/

section Moments

/-- The unnormalized first moment `∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)` of the noise
`y - c • x`; it is `-s² ∇p(y)`. -/
private def noiseFirstMoment (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀

/-- The unnormalized second moment `∫ φ_{s²}(y - c • x) (y - c • x) ⊗ (y - c • x) dμ₀(x)` of the
noise `y - c • x`. -/
private def noiseSecondMoment (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • rankOne ℝ (y - c • x) (y - c • x) ∂μ₀

private theorem noiseFirstMoment_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : noiseFirstMoment μ₀ c s y =
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀ :=
  (rfl)

private theorem noiseSecondMoment_def (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : noiseSecondMoment μ₀ c s y =
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
        rankOne ℝ (y - c • x) (y - c • x) ∂μ₀ :=
  (rfl)

/-- Against a finite measure, `x ↦ φ_{s²}(y - c • x) (y - c • x)` is integrable. -/
private theorem integrable_pdf_sub_smul_sub [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x))
      μ₀ :=
  integrable_multivariateGaussianPDFReal_sub_smul_smul hs continuous_id (K := 1) 2
    (fun z ↦ by simp only [id]; nlinarith [norm_nonneg z]) y

/-- Against a finite measure, `x ↦ φ_{s²}(y - c • x) (y - c • x) ⊗ (y - c • x)` is
integrable. -/
private theorem integrable_pdf_sub_smul_rankOne [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
      rankOne ℝ (y - c • x) (y - c • x)) μ₀ :=
  integrable_multivariateGaussianPDFReal_sub_smul_smul hs (g := fun z ↦ rankOne ℝ z z)
    (by fun_prop) (K := 1) 2 (fun z ↦ by
      rw [norm_rankOne, one_mul]
      nlinarith [norm_nonneg z]) y

end Moments

/-! ### Tweedie's formula -/

/-- The first moment of the unnormalized posterior, multiplied by the signal level:
`c ∫ φ_{s²}(y - c • x) x dμ₀(x) = p(y) y - ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`. The right side
converges for every finite `μ₀`, also when the left integral does not. -/
private theorem smul_integral_pdf_smul [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    c • ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • x ∂μ₀ =
      smoothedDensity μ₀ c s y • y - noiseFirstMoment μ₀ c s y := by
  rw [← integral_smul, smoothedDensity_apply, ← integral_smul_const, noiseFirstMoment_def,
    ← integral_sub ((integrable_multivariateGaussianPDFReal_sub_smul hs y).smul_const y)
      (integrable_pdf_sub_smul_sub hs y)]
  congr 1
  funext x
  rw [← smul_sub, sub_sub_cancel, smul_comm]

/-- The signal level times the denoiser is the observation minus the normalized first moment of
the noise. -/
private theorem smul_denoiser [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    c • denoiser μ₀ c s y = y - (smoothedDensity μ₀ c s y)⁻¹ • noiseFirstMoment μ₀ c s y := by
  rw [denoiser_def, smul_comm, smul_integral_pdf_smul hs, smul_sub, smul_smul,
    inv_mul_cancel₀ (smoothedDensity_pos hs y).ne', one_smul]

/-- **Tweedie's formula, at every point.** For a finite nonzero data law `μ₀`, every signal level
`c` and every noise level `s ≠ 0`, the score of the law of `c • X + s • Z` is
`∇ log p(y) = (c m(y) - y) / s²`, with `m` the denoiser. No moment of `μ₀` is assumed; for `c = 0`
this reads `∇ log p(y) = -y / s²`. -/
theorem noisyScore_eq_denoiser [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = (s ^ 2)⁻¹ • (c • denoiser μ₀ c s y - y) := by
  rw [noisyScore_eq_integral hs, ← noiseFirstMoment_def, smul_denoiser hs, sub_sub_cancel_left,
    smul_neg, neg_smul]

/-- The score is jointly measurable in the signal level, the noise level and the observation,
for every finite data measure: `a ↦ noisyScore μ₀ (c a) (s a) (y a)` is measurable for measurable
families `c a`, `s a` and `y a`. At a fixed level this needs no finiteness
(`TauCeti.Probability.measurable_noisyScore`); jointly, it comes from Tweedie's formula
`TauCeti.Probability.noisyScore_eq_denoiser`. -/
@[fun_prop]
theorem _root_.Measurable.noisyScore [IsFiniteMeasure μ₀] {α : Type*} [MeasurableSpace α]
    {c s : α → ℝ} {y : α → EuclideanSpace ℝ ι} (hc : Measurable c) (hs : Measurable s)
    (hy : Measurable y) : Measurable fun a ↦ noisyScore μ₀ (c a) (s a) (y a) := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · simp only [noisyScore_zero, Pi.zero_apply]
    exact measurable_const
  -- At noise level `0` both sides of Tweedie's formula vanish, since `(0 ^ 2)⁻¹ = 0`. The name
  -- is qualified because inside this proof `noisyScore` resolves to the theorem being stated.
  have h (c s : ℝ) (y : EuclideanSpace ℝ ι) :
      Probability.noisyScore μ₀ c s y = (s ^ 2)⁻¹ • (c • denoiser μ₀ c s y - y) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · exact noisyScore_eq_denoiser hs y
  simp_rw [h]
  fun_prop

/-! ### The posterior covariance as a second moment -/

section Covariance

/-- The second moment of the noise `z = y - c • x` about a point `a` under the unnormalized
posterior: `∫ φ_{s²}(z) (z - a) ⊗ (z - a) = H - a ⊗ G - G ⊗ a + p(y) a ⊗ a`, where `G` and `H` are
the first and second moments of the noise. -/
private theorem integral_pdf_smul_rankOne_sub [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (a y : EuclideanSpace ℝ ι) :
    ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
        rankOne ℝ (y - c • x - a) (y - c • x - a) ∂μ₀ =
      noiseSecondMoment μ₀ c s y - rankOne ℝ a (noiseFirstMoment μ₀ c s y) -
        rankOne ℝ (noiseFirstMoment μ₀ c s y) a + smoothedDensity μ₀ c s y • rankOne ℝ a a := by
  have hz := integrable_pdf_sub_smul_sub (μ₀ := μ₀) (c := c) hs y
  have hH := integrable_pdf_sub_smul_rankOne (μ₀ := μ₀) (c := c) hs y
  have hp := (integrable_multivariateGaussianPDFReal_sub_smul (μ₀ := μ₀) (c := c) hs y).smul_const
    (rankOne ℝ a a)
  -- `R` is the continuous linear map `u ↦ u ⊗ a`; it and `u ↦ a ⊗ u` commute with `∫`.
  set R := (rankOne ℝ (E := EuclideanSpace ℝ ι)).flip a
  have hR (u : EuclideanSpace ℝ ι) : R u = rankOne ℝ u a := ContinuousLinearMap.flip_apply _ _ _
  have hL := (rankOne ℝ a).integrable_comp hz
  set φ := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) (s ^ 2 • 1)
  -- Expand `(z - a) ⊗ (z - a)` by bilinearity of `rankOne`.
  have e (x : EuclideanSpace ℝ ι) : φ (y - c • x) • rankOne ℝ (y - c • x - a) (y - c • x - a) =
      φ (y - c • x) • rankOne ℝ (y - c • x) (y - c • x) -
        rankOne ℝ a (φ (y - c • x) • (y - c • x)) - R (φ (y - c • x) • (y - c • x)) +
        φ (y - c • x) • rankOne ℝ a a := by
    simp only [hR, map_sub, map_smul, sub_apply, smul_apply, smul_sub]
    abel
  rw [integral_congr_ae (ae_of_all _ e), integral_add ((hH.sub' hL).sub' (R.integrable_comp hz)) hp,
    integral_sub (hH.sub' hL) (R.integrable_comp hz), integral_sub hH hL,
    (rankOne ℝ a).integral_comp_commSL (by simp) hz, R.integral_comp_comm hz, integral_smul_const,
    ← smoothedDensity_apply, hR, noiseFirstMoment_def, noiseSecondMoment_def]

/-- The signal level squared times the rank-one operator `(x - m) ⊗ (x - m)`, for `m` the
denoiser at `y`, is `(z - a) ⊗ (z - a)` with `z = y - c • x` and `a = p(y)⁻¹ G` the normalized
first moment of the noise. -/
private theorem sq_smul_rankOne_sub_denoiser [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (x y : EuclideanSpace ℝ ι) :
    c ^ 2 • rankOne ℝ (x - denoiser μ₀ c s y) (x - denoiser μ₀ c s y) =
      rankOne ℝ (y - c • x - (smoothedDensity μ₀ c s y)⁻¹ • noiseFirstMoment μ₀ c s y)
        (y - c • x - (smoothedDensity μ₀ c s y)⁻¹ • noiseFirstMoment μ₀ c s y) := by
  have hcx : c • (x - denoiser μ₀ c s y) =
      -(y - c • x - (smoothedDensity μ₀ c s y)⁻¹ • noiseFirstMoment μ₀ c s y) := by
    rw [smul_sub, smul_denoiser hs]
    abel
  rw [← neg_neg (y - c • x - _), ← hcx]
  ext1 w
  simp only [smul_apply, rankOne_apply, inner_neg_left, real_inner_smul_left, smul_neg, smul_smul]
  module

/-- The signal level squared times the posterior covariance is the normalized second moment of
the noise minus the square of its normalized first moment. -/
private theorem sq_smul_posteriorCov [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    c ^ 2 • posteriorCov μ₀ c s y =
      (smoothedDensity μ₀ c s y)⁻¹ • noiseSecondMoment μ₀ c s y -
        (smoothedDensity μ₀ c s y)⁻¹ ^ 2 •
          rankOne ℝ (noiseFirstMoment μ₀ c s y) (noiseFirstMoment μ₀ c s y) := by
  rw [posteriorCov_def, smul_comm, ← integral_smul]
  simp_rw [smul_comm (c ^ 2), sq_smul_rankOne_sub_denoiser hs _ y]
  rw [integral_pdf_smul_rankOne_sub hs]
  have hp : smoothedDensity μ₀ c s y ≠ 0 := (smoothedDensity_pos hs y).ne'
  set p := smoothedDensity μ₀ c s y
  set g := noiseFirstMoment μ₀ c s y
  ext1 w
  simp only [smul_apply, add_apply, sub_apply, rankOne_apply, real_inner_smul_left, smul_smul]
  rw [show p * (p⁻¹ * ⟪g, w⟫ * p⁻¹) = p⁻¹ * ⟪g, w⟫ by field_simp]
  module

end Covariance

/-! ### The derivative of the score -/

section Derivative

/-- Differentiation under the integral sign of the first moment of the noise, the integral giving
`-s² ∇p(y)`. -/
private theorem hasFDerivAt_noiseFirstMoment [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (noiseFirstMoment μ₀ c s)
      (smoothedDensity μ₀ c s y • ContinuousLinearMap.id ℝ _ -
        (s ^ 2)⁻¹ • noiseSecondMoment μ₀ c s y) y := by
  obtain ⟨C, hC⟩ := exists_one_add_norm_pow_mul_multivariateGaussianPDFReal_smul_one_le
    (ι := ι) (by positivity : 0 < s ^ 2) 2
  have hid : Integrable (fun x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) μ₀ :=
    (integrable_multivariateGaussianPDFReal_sub_smul hs y).smul_const _
  have hrk : Integrable (fun x ↦ ((s ^ 2)⁻¹ *
      multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) •
        rankOne ℝ (y - c • x) (y - c • x)) μ₀ := by
    simpa only [Pi.smul_def, mul_smul] using
      (integrable_pdf_sub_smul_rankOne (μ₀ := μ₀) (c := c) hs y).smul (s ^ 2)⁻¹
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ₀) (x₀ := y)
    (F := fun y x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x))
    (F' := fun y x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) •
        ContinuousLinearMap.id ℝ _ - ((s ^ 2)⁻¹ *
          multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) •
        rankOne ℝ (y - c • x) (y - c • x))
    (bound := fun _ ↦ (1 + (s ^ 2)⁻¹) * C) Filter.univ_mem
    (.of_forall fun y' ↦ (integrable_pdf_sub_smul_sub hs y').aestronglyMeasurable)
    (integrable_pdf_sub_smul_sub hs y) (hid.sub hrk).aestronglyMeasurable
    (.of_forall fun x y' _ ↦ by
      rw [← (hasFDerivAt_multivariateGaussianPDFReal_smul_one_smul_self
        (by positivity : 0 < s ^ 2) (y' - c • x)).fderiv]
      exact (norm_fderiv_multivariateGaussianPDFReal_smul_one_smul_self_le
        (by positivity) _).trans (mul_le_mul_of_nonneg_left (hC _) (by positivity)))
    (integrable_const _)
    (.of_forall fun x y' _ ↦ by
      have h := (hasFDerivAt_multivariateGaussianPDFReal_smul_one_smul_self
        (by positivity : 0 < s ^ 2) (y' - c • x)).comp y' ((hasFDerivAt_id y').sub_const (c • x))
      rwa [comp_id] at h)
  rw [funext (noiseFirstMoment_def μ₀ c s)]
  refine key.congr_fderiv ?_
  rw [integral_sub hid hrk, integral_smul_const, ← smoothedDensity_apply, noiseSecondMoment_def]
  simp only [mul_smul, integral_smul]

/-- **The posterior covariance is a positive operator**, for every data law, every level and
every observation. -/
theorem isPositive_posteriorCov (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : (posteriorCov μ₀ c s y).IsPositive := by
  rw [posteriorCov_def]
  refine (isPositive_integral fun x ↦ ?_).smul_of_nonneg
    (inv_nonneg.2 (smoothedDensity_nonneg μ₀ c s y))
  exact (isPositive_rankOne_self _).smul_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)

/-- **The second-order Tweedie formula, at every point.** For a finite nonzero data law `μ₀`,
every signal level `c` and every noise level `s ≠ 0`, the score of the law of `c • X + s • Z` has
at every `y` the derivative `((c² / s²) Σ(y) - 1) / s²`, with `Σ` the posterior covariance. No
moment of `μ₀` is assumed; for `c = 0` the derivative is `-1 / s²`. -/
theorem hasFDerivAt_noisyScore [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (noisyScore μ₀ c s)
      ((s ^ 2)⁻¹ • ((c ^ 2 / s ^ 2) • posteriorCov μ₀ c s y - ContinuousLinearMap.id ℝ _)) y := by
  have hp0 : smoothedDensity μ₀ c s y ≠ 0 := (smoothedDensity_pos hs y).ne'
  have hp := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_smoothedDensity (μ₀ := μ₀) (c := c) hs y)
  rw [← noiseFirstMoment_def] at hp
  have h := (((hasDerivAt_inv hp0).comp_hasFDerivAt y hp).smul
    (hasFDerivAt_noiseFirstMoment (μ₀ := μ₀) (c := c) hs y)).const_smul (-(s ^ 2)⁻¹)
  rw [funext (noisyScore_eq_integral (μ₀ := μ₀) (c := c) hs)]
  simp only [← noiseFirstMoment_def]
  refine h.congr_fderiv ?_
  rw [div_eq_inv_mul, mul_smul, sq_smul_posteriorCov hs]
  ext1 w
  simp only [Function.comp_apply, smul_apply, sub_apply, add_apply, smulRight_apply,
    ContinuousLinearMap.id_apply, rankOne_apply, toDual_apply_apply, real_inner_smul_left]
  rw [smul_add, smul_sub, inv_smul_smul₀ hp0, ← inv_pow]
  module

/-- **The derivative of the score is bounded below.** For a finite data law, the derivative of the
score is at least `-1 / s²` as a quadratic form: `⟪D(∇ log p)(y) w, w⟫ ≥ -‖w‖² / s²`. This is the
second-order condition for `y ↦ log p(y) + ‖y‖² / (2 s²)` to be convex, that is, for `log p` to be
semiconvex. -/
theorem le_inner_fderiv_noisyScore [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y w : EuclideanSpace ℝ ι) :
    -(‖w‖ ^ 2 / s ^ 2) ≤ ⟪fderiv ℝ (noisyScore μ₀ c s) y w, w⟫ := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · -- For the zero measure the score vanishes identically.
    simp only [noisyScore_zero, fderiv_zero, Pi.zero_apply, zero_apply, inner_zero_left]
    exact neg_nonpos.2 (by positivity)
  rw [(hasFDerivAt_noisyScore hs y).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq]
  have hcov := (isPositive_posteriorCov μ₀ c s y).inner_nonneg_left w
  have : 0 ≤ (s ^ 2)⁻¹ * (c ^ 2 / s ^ 2 * ⟪posteriorCov μ₀ c s y w, w⟫) := by positivity
  rw [mul_sub, div_eq_inv_mul (‖w‖ ^ 2)]
  linarith

/-- The derivative of the score of a finite data measure is symmetric at every observation. -/
theorem isSymmetric_fderiv_noisyScore [IsFiniteMeasure μ₀] (y : EuclideanSpace ℝ ι) :
    (fderiv ℝ (noisyScore μ₀ c s) y).IsSymmetric := by
  by_cases hs : s = 0
  · rw [hs, noisyScore_zero_noise, fderiv_zero]
    exact (IsSelfAdjoint.zero _).isSymmetric
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · rw [noisyScore_zero, fderiv_zero]
    exact (IsSelfAdjoint.zero _).isSymmetric
  rw [(hasFDerivAt_noisyScore hs y).fderiv, ← ContinuousLinearMap.one_def]
  exact ((IsSelfAdjoint.all _).smul
    (((IsSelfAdjoint.all _).smul (isPositive_posteriorCov μ₀ c s y).isSelfAdjoint).sub
      (IsSelfAdjoint.one _))).isSymmetric

end Derivative

/-! ### Bounds for data in a ball -/

/-- If `‖x‖ ≤ R` almost everywhere for a nonzero data measure, the totalized denoiser has norm
at most `R`. When the normalizing density is positive under probability-measure and nonzero-noise
assumptions, it is the posterior mean; without these assumptions the theorem covers the totalized
value. -/
theorem norm_denoiser_le_of_ae_norm_le [NeZero μ₀] {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (y : EuclideanSpace ℝ ι) :
    ‖denoiser μ₀ c s y‖ ≤ R := by
  rcases (smoothedDensity_nonneg μ₀ c s y).eq_or_lt with hp | hp
  · have hR₀ : 0 ≤ R := nonneg_of_ae_abs_le (hR.mono fun x hx ↦ (abs_norm x).trans_le hx)
    simpa [denoiser_def, ← hp] using hR₀
  have := isProbabilityMeasure_gaussianPosteriorMeasure hp
  rw [← integral_id_gaussianPosteriorMeasure]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (gaussianPosteriorMeasure_absolutelyContinuous (c := c) (s := s) (y := y) |>.ae_le hR)

/-- The variance of the projection along `w` is the quadratic form of the posterior covariance
when the centered rank-one operator is integrable. -/
theorem variance_inner_gaussianPosteriorMeasure (w : EuclideanSpace ℝ ι)
    (hg : Integrable (fun x ↦ rankOne ℝ (x - denoiser μ₀ c s y) (x - denoiser μ₀ c s y))
      (gaussianPosteriorMeasure μ₀ c s y)) :
    variance (fun x ↦ ⟪w, x⟫) (gaussianPosteriorMeasure μ₀ c s y) =
      ⟪posteriorCov μ₀ c s y w, w⟫ := by
  have hi : Integrable id (gaussianPosteriorMeasure μ₀ c s y) :=
    hg.of_integrable_rankOne_sub (by fun_prop)
  rw [← integral_id_gaussianPosteriorMeasure] at hg
  rw [← integral_rankOne_sub_denoiser_gaussianPosteriorMeasure,
    ← integral_id_gaussianPosteriorMeasure]
  exact variance_inner_eq_inner_integral_rankOne w hi hg

/-- If `‖x‖ ≤ R` almost everywhere, the quadratic form of the totalized posteriorCov along `w`
is at most `R² ‖w‖²`. When the normalizing density is positive this is a bound on posterior
variance; when it is zero, the operator vanishes. -/
theorem inner_posteriorCov_le_of_ae_norm_le {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (y w : EuclideanSpace ℝ ι) :
    ⟪posteriorCov μ₀ c s y w, w⟫ ≤ R ^ 2 * ‖w‖ ^ 2 := by
  rcases (smoothedDensity_nonneg μ₀ c s y).eq_or_lt with hp | hp
  · simpa [posteriorCov_def, ← hp] using mul_nonneg (sq_nonneg R) (sq_nonneg ‖w‖)
  let ν := gaussianPosteriorMeasure μ₀ c s y
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gaussianPosteriorMeasure hp
  have hb : ∀ᵐ x ∂ν, ‖x‖ ≤ R := gaussianPosteriorMeasure_absolutelyContinuous.ae_le hR
  let X (x : EuclideanSpace ℝ ι) : ℝ := ⟪w, x⟫
  have hX : AEMeasurable X ν := by fun_prop
  have hXb : ∀ᵐ x ∂ν, X x ∈ Set.Icc (-(R * ‖w‖)) (R * ‖w‖) :=
    hb.mono fun x hx ↦ abs_le.mp (by simpa only [X, real_inner_comm x w] using
      (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg w)))
  rw [← variance_inner_gaussianPosteriorMeasure w
    (continuous_id.aestronglyMeasurable.integrable_rankOne_sub_of_ae_norm_le
      (𝕜 := ℝ) hb _)]
  calc
    _ ≤ (((R * ‖w‖) - -(R * ‖w‖)) / 2) ^ 2 := variance_le_sq_of_bounded hXb hX
    _ = _ := by ring

/-- For a nonzero data measure with `‖x‖ ≤ R` almost everywhere, the score has norm at most
`(‖y‖ + |c| R) / s²`. For a finite measure this follows from Tweedie's formula; for an infinite
measure the totalized density vanishes. -/
theorem norm_noisyScore_le_of_ae_norm_le [NeZero μ₀] {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (y : EuclideanSpace ℝ ι) :
    ‖noisyScore μ₀ c s y‖ ≤ (‖y‖ + |c| * R) / s ^ 2 := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases hμ : IsFiniteMeasure μ₀
  swap
  · rw [noisyScore_eq_zero_of_not_isFiniteMeasure hR hμ]
    have hR₀ : 0 ≤ R := nonneg_of_ae_abs_le (hR.mono fun x hx ↦ (abs_norm x).trans_le hx)
    simpa using div_nonneg
      (add_nonneg (norm_nonneg y) (mul_nonneg (abs_nonneg c) hR₀)) (sq_nonneg s)
  rw [noisyScore_eq_denoiser hs, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv,
    mul_comm _ (s ^ 2)⁻¹]
  gcongr
  calc
    ‖c • denoiser μ₀ c s y - y‖ ≤ ‖c • denoiser μ₀ c s y‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ ‖y‖ + |c| * R := by
      rw [norm_smul, Real.norm_eq_abs, add_comm]
      gcongr
      exact norm_denoiser_le_of_ae_norm_le hR y

/-- For a finite nonzero data law with `‖x‖ ≤ R` almost everywhere, the quadratic form of the
score derivative is bounded above by `(c² R² / s⁴ - 1 / s²) ‖w‖²`.
See Chen, Chewi, Li, Li, Salim and Zhang (2023), Appendix B, proof of Lemma 20. -/
theorem inner_fderiv_noisyScore_le_of_ae_norm_le [IsFiniteMeasure μ₀] [NeZero μ₀] {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (y w : EuclideanSpace ℝ ι) :
    ⟪fderiv ℝ (noisyScore μ₀ c s) y w, w⟫ ≤
      (c ^ 2 * R ^ 2 / s ^ 4 - 1 / s ^ 2) * ‖w‖ ^ 2 := by
  by_cases hs : s = 0
  · simp [hs]
  rw [(hasFDerivAt_noisyScore hs y).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq]
  calc
    _ ≤ (s ^ 2)⁻¹ * (c ^ 2 / s ^ 2 * (R ^ 2 * ‖w‖ ^ 2) - ‖w‖ ^ 2) := by
      gcongr
      exact inner_posteriorCov_le_of_ae_norm_le hR y w
    _ = _ := by field_simp

/-- For data with `‖x‖ ≤ R` almost everywhere, the score is globally Lipschitz with constant
`max (1 / s²) (c² R² / s⁴ - 1 / s²)`, using totalized division at zero noise. -/
theorem lipschitzWith_noisyScore_of_ae_norm_le {R : ℝ} (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) :
    LipschitzWith (max (1 / s ^ 2) (c ^ 2 * R ^ 2 / s ^ 4 - 1 / s ^ 2)).toNNReal
      (noisyScore μ₀ c s) := by
  by_cases h : noisyScore μ₀ c s = 0
  · intro x y
    simp [h]
  have hs : s ≠ 0 := by
    rintro rfl
    exact h (noisyScore_zero_noise μ₀ c)
  have : NeZero μ₀ := ⟨fun hμ ↦ h (hμ ▸ noisyScore_zero c s)⟩
  have : IsFiniteMeasure μ₀ := by
    by_contra hμ
    exact h (noisyScore_eq_zero_of_not_isFiniteMeasure hR hμ)
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun y ↦ (hasFDerivAt_noisyScore hs y).differentiableAt) fun y ↦ ?_
  have hK : 0 ≤ max (1 / s ^ 2) (c ^ 2 * R ^ 2 / s ^ 4 - 1 / s ^ 2) := by positivity
  rw [Real.le_toNNReal_iff_coe_le hK, coe_nnNorm]
  refine norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le _
    (isSymmetric_fderiv_noisyScore y) hK fun w hw ↦ ?_
  rw [RCLike.re_to_real, abs_le]
  have hlo := le_inner_fderiv_noisyScore (μ₀ := μ₀) (c := c) hs y w
  have hhi := inner_fderiv_noisyScore_le_of_ae_norm_le (c := c) (s := s) hR y w
  rw [hw, one_pow] at hlo
  rw [hw, one_pow, mul_one] at hhi
  exact ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hhi.trans (le_max_right _ _)⟩

/-! ### Point masses -/

/-- For a point mass `δ_{x₀}` the posterior law is `δ_{x₀}` and the denoiser is `x₀`. -/
@[simp]
theorem denoiser_dirac (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    denoiser (Measure.dirac x₀) c s y = x₀ := by
  rw [denoiser_def, integral_dirac, smoothedDensity_dirac, smul_smul,
    inv_mul_cancel₀ (multivariateGaussianPDFReal_pos
      (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _).ne', one_smul]

/-- For a point mass the posterior covariance vanishes. -/
@[simp]
theorem posteriorCov_dirac (x₀ : EuclideanSpace ℝ ι) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    posteriorCov (Measure.dirac x₀) c s y = 0 := by
  rw [posteriorCov_def, integral_dirac, denoiser_def, integral_dirac, smoothedDensity_dirac]
  rcases eq_or_ne (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x₀)) 0 with hq | hq
  · simp [hq]
  · simp [inv_smul_smul₀ hq]

/-! ### The derivative of the denoiser -/

/-- Where the smoothed density vanishes, the totalized denoiser is `0`. -/
theorem denoiser_eq_zero_of_smoothedDensity_eq_zero {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {y : EuclideanSpace ℝ ι} (h : smoothedDensity μ₀ c s y = 0) : denoiser μ₀ c s y = 0 := by
  simp [denoiser_def, h]

/-- Where the smoothed density vanishes, the totalized posterior covariance is `0`. -/
theorem posteriorCov_eq_zero_of_smoothedDensity_eq_zero {μ₀ : Measure (EuclideanSpace ℝ ι)}
    {y : EuclideanSpace ℝ ι} (h : smoothedDensity μ₀ c s y = 0) : posteriorCov μ₀ c s y = 0 := by
  simp [posteriorCov_def, h]

/-- At signal level `0` and noise level `s ≠ 0` the observation carries no information on the data,
and the denoiser is the mean `μ₀(univ)⁻¹ ∫ x dμ₀` of the normalized data measure, whatever the
observation. With totalized conventions both sides vanish when `μ₀` is zero or of infinite mass. -/
theorem denoiser_zero_signal (μ₀ : Measure (EuclideanSpace ℝ ι)) (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) : denoiser μ₀ 0 s y = (μ₀.real Set.univ)⁻¹ • ∫ x, x ∂μ₀ := by
  have hφ : multivariateGaussianPDFReal 0 (s ^ 2 • 1) y ≠ 0 := (multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _).ne'
  simp only [denoiser_def, smoothedDensity_apply, zero_smul, sub_zero, integral_const,
    smul_eq_mul]
  rw [integral_smul, smul_smul]
  congr 1
  field_simp

/-- At signal level `0` and noise level `s ≠ 0` the posterior covariance is the second moment
`μ₀(univ)⁻¹ ∫ (x - m) ⊗ (x - m) dμ₀` of the normalized data measure about the denoiser `m`, which
by `denoiser_zero_signal` is its mean. With totalized conventions both sides vanish when `μ₀` is
zero or of infinite mass. -/
theorem posteriorCov_zero_signal (μ₀ : Measure (EuclideanSpace ℝ ι)) (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    posteriorCov μ₀ 0 s y = (μ₀.real Set.univ)⁻¹ •
      ∫ x, rankOne ℝ (x - denoiser μ₀ 0 s y) (x - denoiser μ₀ 0 s y) ∂μ₀ := by
  have hφ : multivariateGaussianPDFReal 0 (s ^ 2 • 1) y ≠ 0 := (multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _).ne'
  simp only [posteriorCov_def, smoothedDensity_apply, zero_smul, sub_zero, integral_const,
    smul_eq_mul]
  rw [integral_smul, smul_smul]
  congr 1
  field_simp

/-- At noise level `0` the totalized denoiser does not depend on the observation: the Gaussian
weight at zero covariance is constant. -/
theorem denoiser_zero_noise (μ₀ : Measure (EuclideanSpace ℝ ι)) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    denoiser μ₀ c 0 y = denoiser μ₀ c 0 0 := by
  have h (z : EuclideanSpace ℝ ι) :
      multivariateGaussianPDFReal 0 ((0 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) z =
        multivariateGaussianPDFReal 0 ((0 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) 0 := by
    simp only [multivariateGaussianPDFReal_smul, zero_pow two_ne_zero, inv_zero, zero_mul,
      neg_zero, zero_div, Real.exp_zero]
  simp only [denoiser_def, smoothedDensity_apply, h]

/-- **The derivative of the denoiser.** For a finite data law `μ₀`, every signal level `c` and
every noise level `s`, the denoiser has at every `y` the derivative `(c / s²) Σ(y)`, with `Σ` the
posterior covariance. For `c = 0` the denoiser is constant; for `s = 0` the totalized denoiser
is constant and `c / s² = 0`. -/
theorem hasFDerivAt_denoiser [IsFiniteMeasure μ₀] (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (denoiser μ₀ c s) ((c / s ^ 2) • posteriorCov μ₀ c s y) y := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [funext (denoiser_zero_noise μ₀ c), zero_pow two_ne_zero, div_zero]
    exact (hasFDerivAt_const _ _).congr_fderiv (by ext; simp)
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · have h0 (y : EuclideanSpace ℝ ι) : smoothedDensity (0 : Measure _) c s y = 0 := by simp
    have hd : denoiser (0 : Measure (EuclideanSpace ℝ ι)) c s = fun _ ↦ 0 :=
      funext fun y ↦ denoiser_eq_zero_of_smoothedDensity_eq_zero (h0 y)
    rw [hd, posteriorCov_eq_zero_of_smoothedDensity_eq_zero (h0 y)]
    exact (hasFDerivAt_const _ _).congr_fderiv (by ext; simp)
  rcases eq_or_ne c 0 with rfl | hc
  · rw [funext (denoiser_zero_signal μ₀ hs), zero_div]
    exact (hasFDerivAt_const _ _).congr_fderiv (by ext; simp)
  -- For `c ≠ 0`, Tweedie's formula expresses the denoiser through the score.
  have h := (((hasFDerivAt_noisyScore (μ₀ := μ₀) (c := c) hs y).const_smul (s ^ 2)).add
    (hasFDerivAt_id y)).const_smul c⁻¹
  have hfun : denoiser μ₀ c s = fun y ↦ c⁻¹ • (s ^ 2 • noisyScore μ₀ c s y + y) :=
    funext fun y ↦ by
      rw [noisyScore_eq_denoiser hs, smul_inv_smul₀ (pow_ne_zero 2 hs), sub_add_cancel,
        inv_smul_smul₀ hc]
  rw [hfun]
  refine h.congr_fderiv ?_
  simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hs), one_smul, sub_add_cancel]
  -- What is left is the scalar identity `c⁻¹ * (c ^ 2 / s ^ 2) = c / s ^ 2`.
  congr 1
  field_simp

/-! ### A Gaussian data law -/

/-- For `S` positive semidefinite and `s ≠ 0`, write `A = c² S + s² • 1`, which is positive
definite. Expanding `A A⁻¹ = 1` gives the operator identity `c² S A⁻¹ + s² A⁻¹ = 1`, used to
identify both the posterior mean and the posterior covariance of a Gaussian data law. -/
private theorem toEuclideanCLM_mul_inv_add_smul_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hs : s ≠ 0) (c : ℝ) :
    c ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℝ) S *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (c ^ 2 • S + s ^ 2 • 1)⁻¹) +
      s ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) (c ^ 2 • S + s ^ 2 • 1)⁻¹ = 1 := by
  have hA : (c ^ 2 • S + s ^ 2 • 1).PosDef :=
    (hS.smul (sq_nonneg c)).posDef_add_smul_one (by positivity)
  have h := Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul] at h
  simpa only [map_add, map_smul, map_mul, map_one] using
    congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ)) h

/-- **The denoiser of a Gaussian data law.** For `X ∼ N(m, S)` with `S` positive semidefinite and
`s ≠ 0`, the posterior mean of `X` given `c • X + s • Z = y` is
`m + c S (c² S + s² • 1)⁻¹ (y - c • m)`, affine in the observation. -/
theorem denoiser_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    denoiser (multivariateGaussian m S) c s y =
      m + c • (S * (c ^ 2 • S + s ^ 2 • 1)⁻¹).toEuclideanLin (y - c • m) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [denoiser_zero_signal _ hs, probReal_univ, inv_one, one_smul,
      integral_id_multivariateGaussian, zero_smul, add_zero]
  set B := Matrix.toEuclideanCLM (𝕜 := ℝ) (c ^ 2 • S + s ^ 2 • 1)⁻¹ with hB_def
  -- `u = B (y - c • m)` solves `c² S u + s² u = y - c • m`.
  have hu : c ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) S (B (y - c • m)) + s ^ 2 • B (y - c • m) =
      y - c • m := by
    simpa only [add_apply, smul_apply, mul_apply_eq_comp, comp_apply, one_apply_eq_self] using
      congrArg (· (y - c • m)) (toEuclideanCLM_mul_inv_add_smul_one hS hs c)
  have hT := noisyScore_eq_denoiser (μ₀ := multivariateGaussian m S) (c := c) hs y
  rw [noisyScore_multivariateGaussian m hS hs, ← Matrix.toEuclideanCLM_apply, ← hB_def,
    eq_inv_smul_iff₀ (pow_ne_zero 2 hs)] at hT
  refine smul_right_injective _ hc ?_
  rw [← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp, ← hB_def]
  linear_combination (norm := module) -hT - hu

/-- **The posterior covariance of a Gaussian data law.** For `X ∼ N(m, S)` with `S` positive
semidefinite and `s ≠ 0`, the posterior covariance of `X` given `c • X + s • Z = y` is
`s² S (c² S + s² • 1)⁻¹`, whatever the observation. At `c = 0` it is the covariance `S` of the
data. -/
theorem posteriorCov_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    posteriorCov (multivariateGaussian m S) c s y =
      s ^ 2 • Matrix.toEuclideanCLM (𝕜 := ℝ) (S * (c ^ 2 • S + s ^ 2 • 1)⁻¹) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rcases eq_or_ne c 0 with rfl | hc
  · -- At signal level `0` the posterior is the prior, whose covariance is `S`.
    rw [posteriorCov_zero_signal _ hs, denoiser_multivariateGaussian m hS hs, zero_smul, add_zero,
      probReal_univ, inv_one, one_smul, integral_rankOne_sub_multivariateGaussian m hS,
      ← map_smul, ← Matrix.mul_smul]
    have hinv : ((0 : ℝ) ^ 2 • S + s ^ 2 • 1)⁻¹ = (s ^ 2)⁻¹ • 1 :=
      Matrix.inv_eq_left_inv (by simp [smul_smul, hs2])
    rw [hinv, smul_smul, mul_inv_cancel₀ hs2, one_smul, Matrix.mul_one]
  set B := Matrix.toEuclideanCLM (𝕜 := ℝ) (c ^ 2 • S + s ^ 2 • 1)⁻¹ with hB_def
  have hAB : c ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℝ) S * B) + s ^ 2 • B = 1 :=
    toEuclideanCLM_mul_inv_add_smul_one hS hs c
  rw [map_mul, ← hB_def]
  -- For `c ≠ 0`, compare the two derivatives of the score: the second-order Tweedie formula and
  -- the derivative `-B` of the affine score of `N(c • m, c² S + s² • 1)`.
  have hscore : HasFDerivAt (noisyScore (multivariateGaussian m S) c s) (-B) y := by
    have hfun : noisyScore (multivariateGaussian m S) c s = fun y ↦ -B (y - c • m) := by
      funext y
      rw [noisyScore_multivariateGaussian m hS hs, hB_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact ((B.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (c • m))).neg).congr_fderiv
      (by ext1; simp)
  have hU := (hasFDerivAt_noisyScore (μ₀ := multivariateGaussian m S) (c := c) hs y).unique
    hscore
  rw [inv_smul_eq_iff₀ hs2, sub_eq_iff_eq_add] at hU
  have hid : s ^ 2 • -B + ContinuousLinearMap.id ℝ _ =
      c ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℝ) S * B) := by
    rw [← one_def, ← hAB, smul_neg]
    abel
  have hcs : c ^ 2 / s ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) hs2
  rw [← inv_smul_smul₀ hcs (posteriorCov _ c s y), hU, hid, smul_smul]
  congr 1
  field_simp

/-! ### A symmetric two-point law -/

/-- Against the symmetric two-point measure `a • (δ_{x₀} + δ_{-x₀})`, an integral weighted by the
Gaussian kernel `φ_{s²}(y - c • x)` is `a φ_{s²}(y + c • x₀)` times the combination
`exp (c ⟪x₀, y⟫ / s²)² • f x₀ + f (-x₀)` of the values at the two atoms. -/
theorem integral_multivariateGaussianPDFReal_smul_smul_dirac_add_dirac_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : ℝ≥0∞)
    (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → E) :
    ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • f x
        ∂(a • (Measure.dirac x₀ + Measure.dirac (-x₀))) =
      (a.toReal * multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y + c • x₀)) •
        (Real.exp (c * ⟪x₀, y⟫ / s ^ 2) ^ 2 • f x₀ + f (-x₀)) := by
  have hE := multivariateGaussianPDFReal_zero_smul_one_sub_eq_exp_mul_add
    (by positivity : 0 < s ^ 2) y (c • x₀)
  have he : Real.exp (2 * ⟪y, c • x₀⟫ / s ^ 2) = Real.exp (c * ⟪x₀, y⟫ / s ^ 2) ^ 2 := by
    rw [← Real.exp_natCast_mul, real_inner_smul_right, real_inner_comm]
    congr 1
    push_cast
    ring
  simp only [integral_smul_measure, integrable_dirac, eNorm_lt_top, integral_add_measure,
    integral_dirac]
  rw [smul_neg, sub_neg_eq_add, hE, he]
  module

/-- The smoothed density of the symmetric two-point measure `a • (δ_{x₀} + δ_{-x₀})` is
`a φ_{s²}(y + c • x₀) (exp (c ⟪x₀, y⟫ / s²)² + 1)`. -/
theorem smoothedDensity_smul_dirac_add_dirac_neg (a : ℝ≥0∞) (x₀ : EuclideanSpace ℝ ι)
    (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    smoothedDensity (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) c s y =
      a.toReal * multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y + c • x₀) *
        (Real.exp (c * ⟪x₀, y⟫ / s ^ 2) ^ 2 + 1) := by
  simpa only [smoothedDensity_apply, smul_eq_mul, mul_one] using
    integral_multivariateGaussianPDFReal_smul_smul_dirac_add_dirac_neg (c := c) a x₀ hs y
      fun _ ↦ (1 : ℝ)

/-- **The denoiser of a symmetric two-point law.** For `μ₀ = a • (δ_{x₀} + δ_{-x₀})` with
`0 < a < ∞` (the two-point law is `a = 1/2`) and `s ≠ 0`, the posterior mean of `X` given
`c • X + s • Z = y` is `tanh (c ⟪x₀, y⟫ / s²) • x₀`. -/
theorem denoiser_smul_dirac_add_dirac_neg {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞)
    (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    denoiser (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) c s y =
      Real.tanh (c * ⟪x₀, y⟫ / s ^ 2) • x₀ := by
  have hF : 0 < multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y + c • x₀) :=
    multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _
  have ha' : a.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ha₀, ha⟩
  rw [denoiser_def, smoothedDensity_smul_dirac_add_dirac_neg a x₀ hs,
    integral_multivariateGaussianPDFReal_smul_smul_dirac_add_dirac_neg a x₀ hs y (fun x ↦ x),
    Real.tanh_eq, Real.exp_neg]
  have he₀ := Real.exp_pos (c * ⟪x₀, y⟫ / s ^ 2)
  generalize Real.exp (c * ⟪x₀, y⟫ / s ^ 2) = e at he₀ ⊢
  rw [show e ^ 2 • x₀ + -x₀ = (e ^ 2 - 1) • x₀ by module, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **The posterior covariance of a symmetric two-point law.** For `μ₀ = a • (δ_{x₀} + δ_{-x₀})`
with `0 < a < ∞` and `s ≠ 0`, the posterior covariance at `y` is
`cosh (c ⟪x₀, y⟫ / s²)⁻² • (x₀ ⊗ x₀)`. -/
theorem posteriorCov_smul_dirac_add_dirac_neg {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞)
    (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    posteriorCov (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) c s y =
      (Real.cosh (c * ⟪x₀, y⟫ / s ^ 2) ^ 2)⁻¹ • rankOne ℝ x₀ x₀ := by
  have hF : 0 < multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y + c • x₀) :=
    multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _
  have ha' : a.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨ha₀, ha⟩
  have hR (k : ℝ) : rankOne ℝ (k • x₀) (k • x₀) = k ^ 2 • rankOne ℝ x₀ x₀ := by
    ext1 w; simp [smul_smul, sq]
  obtain ⟨t, ht⟩ : ∃ t, Real.tanh (c * ⟪x₀, y⟫ / s ^ 2) = t := ⟨_, rfl⟩
  have h₁ : x₀ - t • x₀ = (1 - t) • x₀ := by module
  have h₂ : -x₀ - t • x₀ = (-1 - t) • x₀ := by module
  rw [posteriorCov_def, denoiser_smul_dirac_add_dirac_neg ha₀ ha x₀ hs, ht,
    smoothedDensity_smul_dirac_add_dirac_neg a x₀ hs,
    integral_multivariateGaussianPDFReal_smul_smul_dirac_add_dirac_neg a x₀ hs y
      fun x ↦ rankOne ℝ (x - t • x₀) (x - t • x₀), h₁, h₂, hR, hR]
  simp only [smul_smul, ← add_smul]
  congr 1
  rw [← ht, Real.tanh_eq, Real.cosh_eq, Real.exp_neg]
  have he₀ := Real.exp_pos (c * ⟪x₀, y⟫ / s ^ 2)
  generalize Real.exp (c * ⟪x₀, y⟫ / s ^ 2) = e at he₀ ⊢
  field_simp
  ring

/-- **The score of a symmetric two-point law.** For `μ₀ = a • (δ_{x₀} + δ_{-x₀})` with
`0 < a < ∞` and `s ≠ 0`, the score of `c • X + s • Z` is
`(c tanh (c ⟪x₀, y⟫ / s²) • x₀ - y) / s²`. -/
theorem noisyScore_smul_dirac_add_dirac_neg {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞)
    (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    noisyScore (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) c s y =
      (s ^ 2)⁻¹ • ((c * Real.tanh (c * ⟪x₀, y⟫ / s ^ 2)) • x₀ - y) := by
  have : IsFiniteMeasure (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) :=
    ⟨by simp [ha.lt_top]⟩
  have : NeZero (a • (Measure.dirac x₀ + Measure.dirac (-x₀))) :=
    ⟨fun h ↦ by simpa [ha₀] using congrArg (fun μ ↦ μ Set.univ) h⟩
  rw [noisyScore_eq_denoiser hs, denoiser_smul_dirac_add_dirac_neg ha₀ ha x₀ hs, smul_smul]

end TauCeti.Probability
