/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate
public import TauCeti.Probability.Distributions.Gaussian.HeatKernel

import TauCeti.Analysis.Calculus.Gradient.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# The density and score of a law observed through Gaussian noise

Let `X` have an arbitrary law `μ₀` on `EuclideanSpace ℝ ι`, let `Z` be a standard Gaussian vector
independent of `X`, and observe `Y = c • X + s • Z` with `c` real and `s ≠ 0`. Then `Y` has the
density

`p(y) = ∫ φ_{s²}(y - c • x) dμ₀(x)`,

where `φ_{s²}` is the density of the isotropic Gaussian law `N(0, s² • 1)`. No moment assumption
on `μ₀` is needed: since `φ_{s²}` is the heat kernel at time `s² / 2`, all of its derivatives are
bounded, so `p` is positive and smooth and every derivative of `p` is the integral of the
corresponding derivative of `φ_{s²}`. In particular

`∇p(y) = -(1/s²) ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`.

The score of the law of `Y` is `∇ log p = ∇p / p`. It is the object of Tweedie's formula and of
denoising score matching, which express it as a conditional expectation of the noise given `Y`.

## Main definitions

* `TauCeti.Probability.smoothedDensity μ₀ c s`: the density `p` above.
* `TauCeti.Probability.noisyScore μ₀ c s`: its score `∇ log p`.

## Main results

* `TauCeti.Probability.bind_multivariateGaussian_eq_withDensity_smoothedDensity`: mixing the
  Gaussian laws `N(c • x, s² • 1)` over `x ∼ μ₀` gives Lebesgue measure weighted by `p`.
* `TauCeti.Probability.bind_gaussianKernel_eq_withDensity_smoothedDensity`: the same density for
  binding with the Gaussian observation kernel.
* `TauCeti.Probability.conv_multivariateGaussian_eq_withDensity_smoothedDensity`: for `c = 1`,
  the convolution `μ₀ ∗ N(0, s² • 1)` is Lebesgue measure weighted by `p`.
* `TauCeti.Probability.hasLaw_smoothedDensity`: `Y = c • X + s • Z` has density `p`.
* `TauCeti.Probability.lintegral_ofReal_smoothedDensity`,
  `TauCeti.Probability.integrable_smoothedDensity` and
  `TauCeti.Probability.integral_smoothedDensity`: for a finite `μ₀` at nonzero noise level, `p`
  is integrable and its integral is the total mass of `μ₀`.
* `TauCeti.Probability.smoothedDensity_map_smul` and `TauCeti.Probability.smoothedDensity_mul_mul`:
  scaling `X` changes the signal level, and scaling `Y` rescales `p` as a density.
* `TauCeti.Probability.smoothedDensity_pos` and `TauCeti.Probability.contDiff_smoothedDensity`:
  `p` is positive and `C^∞`.
* `TauCeti.Probability.iteratedFDeriv_smoothedDensity`: every derivative of `p` is taken under
  the integral sign.
* `TauCeti.Probability.fderiv_smoothedDensity` and
  `TauCeti.Probability.laplacian_smoothedDensity`: the derivative and Laplacian of `p` are the
  mixtures of the heat-kernel derivative and Laplacian.
* `TauCeti.Probability.hasGradientAt_smoothedDensity`: the gradient formula for `p`.
* `TauCeti.Probability.exists_bound_smoothedDensity_Ioc`: uniform bounds on `p`, its gradient and
  its Laplacian when the noise level stays in a window away from zero.
* `TauCeti.Probability.exists_bound_smoothedDensity`: for a finite `μ₀`, `p` and its derivative
  are bounded.
* `TauCeti.Probability.exists_abs_laplacian_smoothedDensity_le` bounds `|Δp|` by a fixed
  multiple of the density at noise level `2s₀` whenever `s₀² / 2 < s² ≤ 2s₀²`.
* `TauCeti.Probability.exists_abs_log_smoothedDensity_le` bounds `|log p|` by a quadratic
  function of the observation, uniformly over the same variance window.
* `TauCeti.Probability.smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_measure_lt_norm_lt_top`:
  the integral `p` is `0` for a `μ₀` of infinite mass whose mass outside some ball is finite.
* `TauCeti.Probability.smoothedDensity_conv_eq_convolution`: for finite `μ`, `ν`, a signal level
  `c` and `s, u > 0`, the density `r` of `c • (X + Y) + √(s + u) • Z` is the convolution `p ⋆ q`
  of the densities of `c • X + √s • Z₁` and `c • Y + √u • Z₂`.
* `TauCeti.Probability.gradient_smoothedDensity_conv`: `∇r = p ⋆ ∇q`.
* `TauCeti.Probability.gradient_smoothedDensity_conv_eq_integral`: the gradient of the density of
  the sum, written for every real `θ` as `∇r(y) = ∫ (θ q(y - t) ∇p(t) + (1 - θ) p(t) ∇q(y - t)) dt`;
  dividing by `r(y)` expresses the score of the sum as a conditional expectation.
* `TauCeti.Probability.continuousOn_smoothedDensity`: for a finite `μ₀`, `p` is jointly continuous
  in the signal level, the noise level and the point, on the set where the noise level is nonzero.
  The same holds for `∫ φ_{s²}(y - c • x) • g x dμ₀(x)` with `g` integrable against `μ₀`
  (`TauCeti.Probability.continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable`).
* `Measurable.smoothedDensity`: `p` is jointly measurable in the signal level, the noise level
  and the observation.
* `TauCeti.Probability.measurable_noisyScore`: the score is measurable.
* `TauCeti.Probability.noisyScore_eq_inv_smul_gradient` and
  `TauCeti.Probability.noisyScore_eq_integral`: the score is `∇p / p`, explicitly
  `-(1/s²) p(y)⁻¹ ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`.
* `TauCeti.Probability.smoothedDensity_dirac` and `TauCeti.Probability.noisyScore_dirac`: for a
  point mass `μ₀ = δ_{x₀}`, `p = φ_{s²}(· - c • x₀)` and the score is `-(y - c • x₀) / s²`.
* `TauCeti.Probability.smoothedDensity_multivariateGaussian` and
  `TauCeti.Probability.noisyScore_multivariateGaussian`: for `μ₀ = N(m, S)`, `p` is the density of
  `N(c • m, c² S + s² • 1)` and the score is `-(c² S + s² • 1)⁻¹ (y - c • m)`.
* `TauCeti.Probability.integral_multivariateGaussianPDFReal_smul_smul_dirac_add_dirac_neg` and
  `TauCeti.Probability.smoothedDensity_smul_dirac_add_dirac_neg`: for the symmetric two-point
  measure `a • (δ_{x₀} + δ_{-x₀})`, Gaussian-weighted integrals and the smoothed density in closed
  form.

## References

* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  1602–1614, equation (1.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace Laplacian TauCeti
open scoped ENNReal Gradient

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density of `c • X + s • Z`, for `X` with law `μ₀` and an independent standard Gaussian
vector `Z`: the convolution `y ↦ ∫ φ_{s²}(y - c • x) dμ₀(x)` of the image of `μ₀` under `c • ·`
with the density `φ_{s²}` of `N(0, s² • 1)`. It is a density of the law of `c • X + s • Z` when
`μ₀` is a finite measure and `s ≠ 0` (`TauCeti.Probability.hasLaw_smoothedDensity`). -/
def smoothedDensity (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) ∂μ₀

/-- The score `∇ log p` of the smoothed density `p = smoothedDensity μ₀ c s`, that is, of the law
of `c • X + s • Z`. -/
def noisyScore (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  gradient (fun y ↦ Real.log (smoothedDensity μ₀ c s y)) y

variable {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}

/-- The defining formula of the smoothed density. -/
theorem smoothedDensity_apply (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s y = ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) ∂μ₀ :=
  (rfl)

/-- On the zero-dimensional Euclidean space, the smoothed density is the real mass of the
data measure. -/
@[simp]
theorem smoothedDensity_of_isEmpty [IsEmpty ι]
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s y = μ₀.real Set.univ := by
  simp only [smoothedDensity_apply, multivariateGaussianPDFReal_of_isEmpty, integral_const,
    smul_eq_mul, mul_one]

/-- At noise level `0`, the Gaussian weight is constant, so the smoothed density is the
real mass times the zero-covariance Gaussian weight at the origin. -/
@[simp]
theorem smoothedDensity_zero_noise
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c : ℝ)
    (y : EuclideanSpace ℝ ι) : smoothedDensity μ₀ c 0 y =
    μ₀.real Set.univ * multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) 0 0 := by
  have hcov : (0 : Matrix ι ι ℝ) = (0 : ℝ) • 1 := (zero_smul _ _).symm
  rw [hcov, smoothedDensity_apply, ← smul_eq_mul, ← integral_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [multivariateGaussianPDFReal_smul, inv_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]

/-- At noise level `0` the totalized smoothed density is constant, so its gradient vanishes. -/
@[simp]
theorem gradient_smoothedDensity_zero_noise (μ₀ : Measure (EuclideanSpace ℝ ι)) (c : ℝ) :
    ∇ (smoothedDensity μ₀ c 0) = 0 := by
  rw [funext (smoothedDensity_zero_noise μ₀ c)]
  funext y
  simp [gradient]

/-- A data measure of infinite mass whose mass outside some ball is finite has zero totalized
`smoothedDensity` at every signal level, noise level and point. -/
theorem smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_measure_lt_norm_lt_top {R : ℝ}
    (hμ : ¬ IsFiniteMeasure μ₀) (hR : μ₀ {x | R < ‖x‖} < ∞) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s y = 0 := by
  by_cases hs : s = 0
  · have hmass : μ₀.real Set.univ = 0 := by
      rw [Measure.real, not_isFiniteMeasure_iff.mp hμ, ENNReal.toReal_top]
    rw [hs, smoothedDensity_zero_noise, hmass, zero_mul]
  rw [smoothedDensity_apply]
  refine integral_undef fun hi ↦ hμ ⟨?_⟩
  have hball := measure_norm_le_lt_top_of_integrable_multivariateGaussianPDFReal
    (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos hi R
  refine (measure_mono fun x _ ↦ le_or_gt ‖x‖ R).trans_lt
    (measure_union_lt_top hball hR)

/-- A data measure of infinite mass concentrated in a ball has zero totalized
`smoothedDensity`. -/
theorem smoothedDensity_eq_zero_of_not_isFiniteMeasure {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (hμ : ¬ IsFiniteMeasure μ₀)
    (y : EuclideanSpace ℝ ι) : smoothedDensity μ₀ c s y = 0 :=
  smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_measure_lt_norm_lt_top (R := R) hμ
    (by simpa only [not_le] using (ae_iff.1 hR).trans_lt ENNReal.zero_lt_top) y

/-- A data measure of infinite mass with a finite first moment has zero totalized
`smoothedDensity` at every signal level, noise level and point. -/
theorem smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top
    (hμ : ¬ IsFiniteMeasure μ₀) (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s y = 0 := by
  have hint : Integrable (fun x ↦ x) μ₀ := ⟨aestronglyMeasurable_id, hμ₀⟩
  exact smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_measure_lt_norm_lt_top (R := 1) hμ
    ((measure_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)).trans_lt
      (hint.measure_norm_ge_lt_top one_pos)) y

/-- The defining formula of the score. -/
theorem noisyScore_apply (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = gradient (fun y ↦ Real.log (smoothedDensity μ₀ c s y)) y :=
  (rfl)

/-! ### The density of the noisy observation -/

/-- The smoothed density of the zero measure vanishes. -/
@[simp]
theorem smoothedDensity_zero (c s : ℝ) :
    smoothedDensity (0 : Measure (EuclideanSpace ℝ ι)) c s = 0 :=
  funext fun y ↦ by rw [smoothedDensity_apply, integral_zero_measure, Pi.zero_apply]

/-- For `s ≠ 0`, the smoothed density is the integral of the heat kernel at time `s² / 2`. -/
theorem smoothedDensity_eq_integral_heatKernel (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s y = ∫ x, heatKernel (s ^ 2 / 2) (y - c • x) ∂μ₀ := by
  rw [smoothedDensity_apply, multivariateGaussianPDFReal_zero_smul_one (by positivity)]

/-- The smoothed density is nonnegative. -/
theorem smoothedDensity_nonneg (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ)
    (y : EuclideanSpace ℝ ι) : 0 ≤ smoothedDensity μ₀ c s y :=
  integral_nonneg fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _

/-- The smoothed density is jointly measurable in the signal level, the noise level and the
observation, for every s-finite data measure: `a ↦ p(a)` is measurable for measurable families
`c a`, `s a` and `y a`, with `p(a) = smoothedDensity μ₀ (c a) (s a) (y a)`. -/
@[fun_prop]
theorem _root_.Measurable.smoothedDensity [SFinite μ₀] {α : Type*} [MeasurableSpace α]
    {c s : α → ℝ} {y : α → EuclideanSpace ℝ ι} (hc : Measurable c) (hs : Measurable s)
    (hy : Measurable y) : Measurable fun a ↦ smoothedDensity μ₀ (c a) (s a) (y a) := by
  simp_rw [smoothedDensity_apply]
  have h : Measurable fun q : α × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal 0 (s q.1 ^ 2 • 1) (y q.1 - c q.1 • q.2) :=
    (EuclideanSpace.measurable_multivariateGaussianPDFReal_smul 0 1).comp
      (f := fun q : α × EuclideanSpace ℝ ι ↦ (s q.1 ^ 2, y q.1 - c q.1 • q.2)) (by fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ₀)).measurable

/-- The smoothed density is measurable, for every `s`. -/
@[fun_prop]
theorem measurable_smoothedDensity (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c s : ℝ) :
    Measurable (smoothedDensity μ₀ c s) :=
  measurable_const.smoothedDensity measurable_const measurable_id

/-- The smoothed density of a nonzero finite measure is positive. -/
theorem smoothedDensity_pos [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) : 0 < smoothedDensity μ₀ c s y := by
  rw [smoothedDensity_eq_integral_heatKernel hs, integral_pos_iff_support_of_nonneg
    (fun _ ↦ (heatKernel_pos (by positivity : 0 < s ^ 2 / 2) _).le)
    (integrable_heatKernel_comp (by positivity) (by fun_prop)),
    Function.support_eq_univ fun _ ↦ (heatKernel_pos (by positivity : 0 < s ^ 2 / 2) _).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne μ₀)

/-- **Gaussian smoothing of a finite measure has a density.** Mixing the isotropic Gaussian laws
`N(c • x, s² • 1)` over `x ∼ μ₀` gives Lebesgue measure weighted by the smoothed density. -/
theorem bind_multivariateGaussian_eq_withDensity_smoothedDensity [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    μ₀.bind (fun x ↦ multivariateGaussian (c • x) (s ^ 2 • 1)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y) := by
  have hs2 : 0 < s ^ 2 := by positivity
  simp_rw [multivariateGaussian_smul_one_eq_withDensity_sub hs2]
  rw [Measure.bind_withDensity μ₀ volume (by fun_prop)]
  congr 1
  funext y
  rw [smoothedDensity_apply, multivariateGaussianPDFReal_zero_smul_one hs2,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_heatKernel_comp (by positivity) (by fun_prop))
      (.of_forall fun x ↦ (heatKernel_pos (by positivity : 0 < s ^ 2 / 2) _).le)]

/-- The law of the data at a level `(c, s)` with `s ≠ 0` has Lebesgue density
`smoothedDensity μ₀ c s`. -/
theorem bind_gaussianKernel_eq_withDensity_smoothedDensity
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ₀] {c s : ℝ} (hs : s ≠ 0) :
    μ₀.bind (gaussianKernel c (s ^ 2)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y) := by
  have h : (gaussianKernel c (s ^ 2) :
      EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
      fun x ↦ multivariateGaussian (c • x) (s ^ 2 • 1) := by
    funext x
    exact gaussianKernel_apply c (s ^ 2) x
  rw [h, bind_multivariateGaussian_eq_withDensity_smoothedDensity hs]

/-- **Gaussian smoothing as a convolution.** For a finite measure `μ₀` and `s ≠ 0`, the
convolution `μ₀ ∗ N(0, s² • 1)`, which is the law of `X + s • Z`, is Lebesgue measure weighted by
the smoothed density `smoothedDensity μ₀ 1 s`. -/
theorem conv_multivariateGaussian_eq_withDensity_smoothedDensity [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    μ₀ ∗ multivariateGaussian 0 (s ^ 2 • 1) =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ 1 s y) := by
  have htrans (x : EuclideanSpace ℝ ι) :
      (multivariateGaussian 0 (s ^ 2 • 1)).map (x + ·) =
        multivariateGaussian ((1 : ℝ) • x) (s ^ 2 • 1) := by
    simpa using map_add_smul_multivariateGaussian 0 (Matrix.PosSemidef.one.smul (sq_nonneg s)) x 1
  rw [← bind_multivariateGaussian_eq_withDensity_smoothedDensity hs, ← funext htrans,
    Measure.bind_map_add_eq_conv _ _ (f := fun x ↦ x) measurable_id', Measure.map_id']

/-- Smoothing the image of `μ₀` under `x ↦ a • x` at signal level `c` is smoothing `μ₀` at signal
level `c * a`: both are densities of `c • (a • X) + s • Z`. -/
@[simp]
theorem smoothedDensity_map_smul (μ₀ : Measure (EuclideanSpace ℝ ι)) (a c s : ℝ) :
    smoothedDensity (μ₀.map (a • ·)) c s = smoothedDensity μ₀ (c * a) s := by
  funext y
  rw [smoothedDensity_apply, smoothedDensity_apply, integral_map (by fun_prop)
    (by fun_prop : Measurable fun x ↦
      multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)).aestronglyMeasurable]
  simp_rw [smul_smul]

/-- **Scaling the observation.** Multiplying the signal level and the noise level by `a ≠ 0`
turns the density of `Y = c • X + s • Z` into the density of `a • Y`:
`p_{a c, a s}(y) = |a|⁻ⁿ p_{c, s}(a⁻¹ • y)`, with `n` the dimension. -/
theorem smoothedDensity_mul_mul {a : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ (a * c) (a * s) y =
      |a|⁻¹ ^ Fintype.card ι * smoothedDensity μ₀ c s (a⁻¹ • y) := by
  rw [smoothedDensity_eq_integral_heatKernel (mul_ne_zero ha hs),
    smoothedDensity_eq_integral_heatKernel hs, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hy : a⁻¹ • y - c • x = a⁻¹ • (y - (a * c) • x) := by
    rw [smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  rw [show (a * s) ^ 2 / 2 = a ^ 2 * (s ^ 2 / 2) by ring,
    heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg a), Real.sqrt_sq_eq_abs,
    finrank_euclideanSpace, hy]
  congr 1
  refine heatKernel_eq_of_norm_eq _ ?_
  simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_abs]

/-- At nonzero noise level, the smoothed density of a finite measure has lower integral the total
mass. -/
theorem lintegral_ofReal_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (smoothedDensity μ₀ c s y) = μ₀ Set.univ := by
  have h := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ₀.map (c • ·)) hs
  simp only [smoothedDensity_map_smul, one_mul] at h
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h,
    Measure.conv_apply_univ, Measure.map_apply (measurable_const_smul c) MeasurableSet.univ,
    Set.preimage_univ, measure_univ (μ := multivariateGaussian _ _), mul_one]

/-- The smoothed density of a finite measure is integrable, for every signal level and nonzero
noise level. -/
theorem integrable_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    Integrable (smoothedDensity μ₀ c s) :=
  ⟨(measurable_smoothedDensity μ₀ c s).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (smoothedDensity_nonneg μ₀ c s))).2
      (by rw [lintegral_ofReal_smoothedDensity hs]; exact measure_lt_top _ _)⟩

/-- At nonzero noise level, the smoothed density of a finite measure integrates to its total
mass. -/
theorem integral_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    ∫ y, smoothedDensity μ₀ c s y = μ₀.real Set.univ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (smoothedDensity_nonneg μ₀ c s))
    (measurable_smoothedDensity μ₀ c s).aestronglyMeasurable, lintegral_ofReal_smoothedDensity hs,
    measureReal_def]

/-- **The density of a Gaussian observation.** If `X` has a finite law `μ₀` and `Z` is a standard
Gaussian vector independent of `X`, then for `s ≠ 0` the observation `c • X + s • Z` has the
density `smoothedDensity μ₀ c s`. No moment assumption on `μ₀` is needed. -/
theorem hasLaw_smoothedDensity [IsFiniteMeasure μ₀] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hs : s ≠ 0) :
    HasLaw (fun ω ↦ c • X ω + s • Z ω)
      (volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y)) P := by
  have hcX : HasLaw (fun ω ↦ c • X ω) (μ₀.map (c • ·)) P :=
    (hasLaw_map (by fun_prop)).comp hX
  have hsZ : HasLaw (fun ω ↦ s • Z ω) (multivariateGaussian 0 (s ^ 2 • 1)) P := by
    have h :=
      EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian (0 : EuclideanSpace ℝ ι) s
    simp only [zero_add] at h
    rw [h]
    exact (hasLaw_map (by fun_prop)).comp hZ
  have hind : (fun ω ↦ c • X ω) ⟂ᵢ[P] (fun ω ↦ s • Z ω) :=
    hXZ.comp (measurable_const_smul c) (measurable_const_smul s)
  have htrans (x : EuclideanSpace ℝ ι) :
      (multivariateGaussian 0 (s ^ 2 • 1)).map (c • x + ·) =
        multivariateGaussian (c • x) (s ^ 2 • 1) := by
    simpa using map_add_smul_multivariateGaussian 0 (Matrix.PosSemidef.one.smul (sq_nonneg s))
      (c • x) 1
  have hlaw := hind.hasLaw_fun_add hcX hsZ
  rwa [← Measure.bind_map_add_eq_conv _ _ (measurable_const_smul c), funext htrans,
    bind_multivariateGaussian_eq_withDensity_smoothedDensity hs] at hlaw

/-! ### Smoothness and the gradient -/

section Smoothness

open scoped ContDiff

/-- The smoothed density has a Taylor series of every order whose terms are the integrals of the
derivatives of the Gaussian kernel. -/
private theorem exists_hasFTaylorSeriesUpTo_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    ∃ p, HasFTaylorSeriesUpTo ∞ (smoothedDensity μ₀ c s) p ∧ ∀ y (k : ℕ), p y k =
      ∫ x, iteratedFDeriv ℝ k (multivariateGaussianPDFReal 0 (s ^ 2 • 1)) (y - c • x) ∂μ₀ := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hφ : ContDiff ℝ ∞ (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) (s ^ 2 • 1)) :=
    contDiff_multivariateGaussianPDFReal_smul_one hs2 0
  have hshift (x : EuclideanSpace ℝ ι) :
      ContDiff ℝ ∞ fun y ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) :=
    hφ.comp (contDiff_id.sub contDiff_const)
  choose C hC using exists_norm_iteratedFDeriv_multivariateGaussianPDFReal_smul_one_le
    (ι := ι) hs2 0
  have h := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ₀) (n := ∞)
    (F := fun y x ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x))
    (p := fun y x ↦ ftaylorSeries ℝ
      (fun z ↦ multivariateGaussianPDFReal 0 (s ^ 2 • 1) (z - c • x)) y)
    (bound := fun k _ ↦ C k) isOpen_univ (fun y _ k _ ↦ ?_) (.of_forall fun x y _ k _ ↦ ?_)
    (fun k _ ↦ integrable_const _)
    (.of_forall fun x ↦ hasFTaylorSeriesUpToOn_univ_iff.2 (hshift x).ftaylorSeries)
  · refine ⟨_, hasFTaylorSeriesUpToOn_univ_iff.1 h, fun y k ↦ ?_⟩
    simp only [ftaylorSeries, iteratedFDeriv_comp_sub]
  · simp only [ftaylorSeries, iteratedFDeriv_comp_sub]
    exact ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (by fun_prop)).aestronglyMeasurable
  · simp only [ftaylorSeries, iteratedFDeriv_comp_sub]
    exact hC k _

/-- **The smoothed density is smooth.** -/
theorem contDiff_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    ContDiff ℝ ∞ (smoothedDensity μ₀ c s) :=
  (exists_hasFTaylorSeriesUpTo_smoothedDensity hs).choose_spec.1.contDiff

/-- **Every derivative of the smoothed density is taken under the integral sign:**
`D^k p(y) = ∫ D^k φ_{s²}(y - c • x) dμ₀(x)`. -/
theorem iteratedFDeriv_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) (k : ℕ)
    (y : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ k (smoothedDensity μ₀ c s) y =
      ∫ x, iteratedFDeriv ℝ k (multivariateGaussianPDFReal 0 (s ^ 2 • 1)) (y - c • x) ∂μ₀ := by
  obtain ⟨p, hp, hpk⟩ := exists_hasFTaylorSeriesUpTo_smoothedDensity (μ₀ := μ₀) (c := c) hs
  rw [← hp.eq_iteratedFDeriv (by exact_mod_cast le_top) y, hpk]

/-- The derivative of the smoothed density is the mixture of the kernel derivatives. -/
theorem fderiv_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    fderiv ℝ (smoothedDensity μ₀ c s) y =
      ∫ x, fderiv ℝ (heatKernel (s ^ 2 / 2)) (y - c • x) ∂μ₀ := by
  let C := continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι) ℝ
  calc
    _ = C (iteratedFDeriv ℝ 1 (smoothedDensity μ₀ c s) y) :=
      (continuousMultilinearCurryFin1_iteratedFDeriv_one _ _).symm
    _ = C (∫ x, iteratedFDeriv ℝ 1 (heatKernel (s ^ 2 / 2)) (y - c • x) ∂μ₀) := by
      rw [iteratedFDeriv_smoothedDensity hs, multivariateGaussianPDFReal_zero_smul_one
        (by positivity)]
    _ = ∫ x, C (iteratedFDeriv ℝ 1 (heatKernel (s ^ 2 / 2)) (y - c • x)) ∂μ₀ :=
      (C.toContinuousLinearEquiv.integral_comp_comm _).symm
    _ = _ := integral_congr_ae (.of_forall fun _ ↦
      continuousMultilinearCurryFin1_iteratedFDeriv_one _ _)

/-- The Laplacian of the smoothed density is the mixture of the kernel Laplacians. -/
theorem laplacian_smoothedDensity [IsFiniteMeasure μ₀] {c s : ℝ} (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    Δ (smoothedDensity μ₀ c s) y =
      ∫ x, Δ (heatKernel (s ^ 2 / 2) : EuclideanSpace ℝ ι → ℝ) (y - c • x) ∂μ₀ := by
  rw [laplacian_eq_traceL_iteratedFDeriv, iteratedFDeriv_smoothedDensity hs,
    multivariateGaussianPDFReal_zero_smul_one (by positivity)]
  let L := ∑ i, ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 2 => EuclideanSpace ℝ ι) ℝ
      ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i,
        stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι) i]
  have hint := integrable_iteratedFDeriv_heatKernel_comp
    (by positivity : 0 < s ^ 2 / 2) 2
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ y - c • x) μ₀ by fun_prop)
  exact (L.integral_comp_comm hint).symm.trans
    (integral_congr_ae (.of_forall fun x ↦ (laplacian_eq_traceL_iteratedFDeriv _ _).symm))

/-- **The gradient of the smoothed density:**
`∇p(y) = -(1/s²) ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`. -/
theorem hasGradientAt_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasGradientAt (smoothedDensity μ₀ c s)
      (-(s ^ 2)⁻¹ • ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀)
      y := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hscale : 2 * (s ^ 2 / 2) = s ^ 2 := by ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((contDiff_smoothedDensity hs).differentiable (by simp) y).hasFDerivAt.congr_fderiv ?_
  rw [fderiv_smoothedDensity hs, multivariateGaussianPDFReal_zero_smul_one hs2, ← integral_smul]
  refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
    ((toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.integral_comp_comm _)
  have hgradient := hasGradientAt_heatKernel (s ^ 2 / 2) (y - c • x)
  rw [hscale] at hgradient
  exact hgradient.hasFDerivAt.fderiv

/-- The gradient of the smoothed density, as a value. -/
theorem gradient_smoothedDensity [IsFiniteMeasure μ₀] (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    gradient (smoothedDensity μ₀ c s) y =
      -(s ^ 2)⁻¹ • ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀ :=
  (hasGradientAt_smoothedDensity hs y).gradient

/-- The smoothed density, its gradient, and its Laplacian are uniformly bounded in space and
signal level when the heat-kernel time `s ^ 2 / 2` lies in `(t₀ / 2, 2 * t₀]` for
`t₀ = s₀ ^ 2 / 2 > 0`. -/
theorem exists_bound_smoothedDensity_Ioc (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ∃ Cp Cgrad Clap, 0 ≤ Cp ∧ 0 ≤ Cgrad ∧ 0 ≤ Clap ∧
      ∀ {c s : ℝ}, (s₀ ^ 2 / 2) / 2 < s ^ 2 / 2 → s ^ 2 / 2 ≤ 2 * (s₀ ^ 2 / 2) →
        ∀ x : EuclideanSpace ℝ ι,
          |smoothedDensity μ₀ c s x| ≤ Cp ∧
          ‖∇ (smoothedDensity μ₀ c s) x‖ ≤ Cgrad ∧
          |Δ (smoothedDensity μ₀ c s) x| ≤ Clap := by
  have ht₀ : 0 < s₀ ^ 2 / 2 := by positivity
  obtain ⟨B₀, hB₀, h0⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_Ioc (E := EuclideanSpace ℝ ι) ht₀ 0
  obtain ⟨B₁, hB₁, h1⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_Ioc (E := EuclideanSpace ℝ ι) ht₀ 1
  obtain ⟨B₂, hB₂, h2⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_Ioc (E := EuclideanSpace ℝ ι) ht₀ 2
  set M₀ := μ₀.real Set.univ
  set d := (Fintype.card ι : ℝ)
  refine ⟨B₀ * M₀, B₁ * M₀, d * B₂ * M₀, by positivity, by positivity, by positivity,
    fun {c s} hs1 hs2 x ↦ ?_⟩
  have hsp : s ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero] at hs1; linarith
  have hp : |smoothedDensity μ₀ c s x| ≤ B₀ * M₀ := by
    rw [smoothedDensity_eq_integral_heatKernel hsp, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := μ₀) (.of_forall fun z ↦ by
      simpa only [norm_iteratedFDeriv_zero] using h0 (s ^ 2 / 2) hs1 hs2 (x - c • z))).trans_eq
      (by simp [M₀])
  have hg : ‖∇ (smoothedDensity μ₀ c s) x‖ ≤ B₁ * M₀ := by
    rw [gradient, LinearIsometryEquiv.norm_map, fderiv_smoothedDensity hsp]
    simpa [M₀, mul_comm] using norm_integral_le_of_norm_le_const (μ := μ₀) (.of_forall fun z ↦ by
      simpa only [norm_iteratedFDeriv_one] using h1 (s ^ 2 / 2) hs1 hs2 (x - c • z))
  have hΔ : |Δ (smoothedDensity μ₀ c s) x| ≤ d * B₂ * M₀ := by
    rw [laplacian_smoothedDensity hsp, ← Real.norm_eq_abs]
    have hpt : ∀ z : EuclideanSpace ℝ ι,
        ‖Δ (heatKernel (s ^ 2 / 2) : EuclideanSpace ℝ ι → ℝ) (x - c • z)‖ ≤ d * B₂ := fun z ↦ by
      refine (norm_laplacian_le_norm_iteratedFDeriv_two _ _).trans ?_
      rw [finrank_euclideanSpace]
      exact mul_le_mul_of_nonneg_left (h2 (s ^ 2 / 2) hs1 hs2 (x - c • z)) (by positivity)
    simpa [M₀, mul_comm] using norm_integral_le_of_norm_le_const (μ := μ₀) (.of_forall hpt)
  exact ⟨hp, hg, hΔ⟩

/-- The smoothed density of a finite measure is bounded and has bounded derivative. At noise
level `0` it is constant. -/
theorem exists_bound_smoothedDensity (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    (c s : ℝ) :
    ∃ M C : ℝ, (∀ y, ‖smoothedDensity μ₀ c s y‖ ≤ M) ∧
      ∀ y, ‖fderiv ℝ (smoothedDensity μ₀ c s) y‖ ≤ C := by
  rcases eq_or_ne s 0 with rfl | hs
  · refine ⟨_, 0, fun y ↦ (congrArg norm (smoothedDensity_zero_noise μ₀ c y)).le, fun y ↦ ?_⟩
    simp [funext (smoothedDensity_zero_noise μ₀ c)]
  obtain ⟨M, C, _, -, -, -, h⟩ := exists_bound_smoothedDensity_Ioc μ₀ hs
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨M, C, fun y ↦ (Real.norm_eq_abs _).trans_le (h (by linarith) (by linarith) y).1,
    fun y ↦ ?_⟩
  rw [← norm_gradient_eq_norm_fderiv]
  exact (h (by linarith) (by linarith) y).2.1

/-- Near any nonzero noise level, a fixed multiple of the density with twice the noise
dominates the absolute Laplacian. The multiple is independent of the signal level and law. -/
theorem exists_abs_laplacian_smoothedDensity_le {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ∃ B, 0 ≤ B ∧ ∀ (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀] {c s : ℝ},
      s₀ ^ 2 / 2 < s ^ 2 → s ^ 2 ≤ 2 * s₀ ^ 2 → ∀ y,
        |Δ (smoothedDensity μ₀ c s) y| ≤ B * smoothedDensity μ₀ c (2 * s₀) y := by
  obtain ⟨B, hB, h⟩ := exists_abs_laplacian_heatKernel_le (E := EuclideanSpace ℝ ι)
    (by positivity : 0 < s₀ ^ 2 / 2)
  refine ⟨B, hB, fun μ₀ _ {c s} h₁ h₂ y ↦ ?_⟩
  have hs := sq_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁)
  have he : (2 * s₀) ^ 2 / 2 = 4 * (s₀ ^ 2 / 2) := by ring
  rw [laplacian_smoothedDensity hs, smoothedDensity_eq_integral_heatKernel (by positivity),
    he, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_heatKernel_comp (by positivity) (by fun_prop)).const_mul _)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact h _ (by linarith) (by linarith) _

/-- Compare the density at the origin at half the reference noise level with the
density at an arbitrary point at nearby noise levels. -/
private theorem smoothedDensity_half_zero_le_mul_exp_mul [IsFiniteMeasure μ₀] {s₀ : ℝ}
    (h₁ : s₀ ^ 2 / 2 < s ^ 2) (h₂ : s ^ 2 ≤ 2 * s₀ ^ 2)
    (y : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c (s₀ / 2) 0 ≤
      (2 ^ ((Fintype.card ι : ℝ) / 2) * 4 ^ ((Fintype.card ι : ℝ) / 2)) *
        exp (‖y‖ ^ 2 / (s₀ ^ 2 / 2)) * smoothedDensity μ₀ c s y := by
  have hs := sq_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁)
  have hs₀ : s₀ ≠ 0 := by rintro rfl; linarith
  let a := (s₀ / 2) ^ 2 / 2
  have ha : 0 < a := by unfold a; positivity
  have he : s₀ ^ 2 / 2 = 4 * a := by unfold a; ring
  rw [smoothedDensity_eq_integral_heatKernel (by positivity),
    smoothedDensity_eq_integral_heatKernel hs,
    ← integral_const_mul, he]
  refine integral_mono (integrable_heatKernel_comp (by positivity) (by fun_prop))
    ((integrable_heatKernel_comp (by positivity) (by fun_prop)).const_mul _) fun x ↦ ?_
  -- Translate at time `a`, then compare the resulting kernel at `2a` to the one at `s²/2`.
  have h := heatKernel_add_le ha (y - c • x) (-y)
  rw [norm_neg, finrank_euclideanSpace, sub_add_eq_add_sub, add_neg_cancel] at h
  have h' := heatKernel_le_mul_heatKernel (s := 2 * a) (s' := s ^ 2 / 2)
    (by positivity) (by linarith) (y - c • x)
  rw [finrank_euclideanSpace] at h'
  have hratio : s ^ 2 / 2 / (2 * a) ≤ 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  refine h.trans ?_
  have hpos := heatKernel_pos (by positivity : 0 < s ^ 2 / 2) (y - c • x)
  grw [h', hratio]
  exact le_of_eq (by ac_rfl)

/-- For a finite measure, the absolute log-density grows at most quadratically in space,
uniformly when the noise variance stays within a factor two of a fixed positive variance.
No moment assumption on the measure is required. -/
theorem exists_abs_log_smoothedDensity_le (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] (c : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≠ 0) :
    ∃ A : ℝ, ∀ {s : ℝ}, s₀ ^ 2 / 2 < s ^ 2 → s ^ 2 ≤ 2 * s₀ ^ 2 → ∀ y,
      |log (smoothedDensity μ₀ c s y)| ≤ A + ‖y‖ ^ 2 / (s₀ ^ 2 / 2) := by
  by_cases hμ : μ₀ = 0
  · subst μ₀
    exact ⟨0, fun _ _ _ ↦ by simp [div_nonneg, sq_nonneg]⟩
  have : NeZero μ₀ := ⟨hμ⟩
  obtain ⟨C, _, _, _, _, _, hC⟩ := exists_bound_smoothedDensity_Ioc μ₀ hs₀
  let K : ℝ := 2 ^ ((Fintype.card ι : ℝ) / 2) * 4 ^ ((Fintype.card ι : ℝ) / 2)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max C (log K - log (smoothedDensity μ₀ c (s₀ / 2) 0)), fun {s} h₁ h₂ y ↦ ?_⟩
  have hs := sq_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁)
  have hp := smoothedDensity_pos (μ₀ := μ₀) (c := c) hs y
  have hl := Real.log_le_log (smoothedDensity_pos (by positivity) _)
    (smoothedDensity_half_zero_le_mul_exp_mul (μ₀ := μ₀) (c := c) h₁ h₂ y)
  rw [log_mul (mul_pos hK (exp_pos _)).ne' hp.ne', log_mul hK.ne' (exp_pos _).ne',
    log_exp] at hl
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_max_right C (log K - log (smoothedDensity μ₀ c (s₀ / 2) 0))]
  · have hu := (le_abs_self _).trans (hC (s := s) (c := c) (by linarith) (by linarith) y).1
    exact (log_le_self hp.le).trans (hu.trans (le_add_of_le_of_nonneg
      (le_max_left _ _) (by positivity)))

end Smoothness

/-! ### The density and the score of a sum

Let `X` and `Y` be independent with finite laws `μ` and `ν`, and let `Z₁`, `Z₂` be independent
standard Gaussian vectors, independent of `X` and `Y`. For `s, u > 0` the variables
`X + √s Z₁` and `Y + √u Z₂` have the densities `p = smoothedDensity μ 1 √s` and
`q = smoothedDensity ν 1 √u`, and their sum `(X + Y) + √(s + u) Z` has the density
`r = smoothedDensity (μ ∗ ν) 1 √(s + u)`. Then `r = p ⋆ q`, and differentiating under the integral
on either factor gives `∇r = p ⋆ ∇q = ∇p ⋆ q`. -/

section Sum

open ContinuousLinearMap
open scoped Convolution

variable {μ ν : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {u : ℝ}

/-- The signal level `1` case of `TauCeti.Probability.smoothedDensity_conv_eq_convolution`. -/
private theorem smoothedDensity_one_conv_eq_convolution (hs : 0 < s) (hu : 0 < u) :
    smoothedDensity (μ ∗ ν) 1 √(s + u) =
      smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  have hsu' : √(s + u) ≠ 0 := Real.sqrt_ne_zero'.2 (add_pos hs hu)
  have hp := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs'
  have hq := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := ν) hu'
  have hr := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ ∗ ν) hsu'
  rw [Real.sq_sqrt hs.le] at hp
  rw [Real.sq_sqrt hu.le] at hq
  rw [Real.sq_sqrt (add_pos hs hu).le] at hr
  have hN : multivariateGaussian (0 : EuclideanSpace ℝ ι) (s • 1) ∗
      multivariateGaussian 0 (u • 1) = multivariateGaussian 0 ((s + u) • 1) := by
    rw [multivariateGaussian_conv_multivariateGaussian _ _ (Matrix.PosSemidef.one.smul hs.le)
      (Matrix.PosSemidef.one.smul hu.le), add_zero, add_smul]
  -- The law of `Y₁ + Y₂` is that of `(X + Y) + √(s + u) Z`.
  have hlaw : (μ ∗ multivariateGaussian 0 (s • 1)) ∗ (ν ∗ multivariateGaussian 0 (u • 1)) =
      (μ ∗ ν) ∗ multivariateGaussian 0 ((s + u) • 1) := by
    rw [← hN, Measure.conv_assoc, Measure.conv_assoc, ← Measure.conv_assoc _ ν,
      Measure.conv_comm _ ν, Measure.conv_assoc]
  obtain ⟨M, -, hM, -⟩ := exists_bound_smoothedDensity ν 1 √u
  have hpi := integrable_smoothedDensity (μ₀ := μ) (c := 1) hs'
  have hqc : Continuous (smoothedDensity ν 1 √u) := (contDiff_smoothedDensity hu').continuous
  have hpq : ConvolutionExists (smoothedDensity μ 1 √s) (smoothedDensity ν 1 √u) (mul ℝ ℝ) :=
    convolutionExists_of_integrable_of_ae_norm_le _ hpi hqc.aestronglyMeasurable (.of_forall hM)
  have hpq0 (y) : 0 ≤ (smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u) y := by
    rw [convolution_mul]
    exact integral_nonneg fun t ↦ mul_nonneg (smoothedDensity_nonneg _ _ _ _)
      (smoothedDensity_nonneg _ _ _ _)
  have hpqc : Continuous (smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u) :=
    BddAbove.continuous_convolution_right_of_integrable _ ⟨M, Set.forall_mem_range.2 hM⟩ hpi hqc
  rw [hp, hq, hr, conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_smoothedDensity _ _ _) (measurable_smoothedDensity _ _ _)
    (smoothedDensity_nonneg _ _ _) (smoothedDensity_nonneg _ _ _) (.of_forall hpq),
    withDensity_eq_iff_of_sigmaFinite hpqc.measurable.ennreal_ofReal.aemeasurable
      (measurable_smoothedDensity _ _ _).ennreal_ofReal.aemeasurable] at hlaw
  refine ((Continuous.ae_eq_iff_eq volume (contDiff_smoothedDensity hsu').continuous hpqc).1 ?_)
  filter_upwards [hlaw] with y hy
  exact ((ENNReal.ofReal_eq_ofReal_iff (hpq0 y) (smoothedDensity_nonneg _ _ _ y)).1 hy).symm

/-- **The density of a sum is the convolution of the densities.** For finite measures `μ`, `ν`,
a signal level `c` and `s, u > 0`, the density of `c • (X + Y) + √(s + u) • Z` is the convolution
of the densities of `c • X + √s • Z₁` and `c • Y + √u • Z₂`. -/
theorem smoothedDensity_conv_eq_convolution (hs : 0 < s) (hu : 0 < u) :
    smoothedDensity (μ ∗ ν) c √(s + u) =
      smoothedDensity μ c √s ⋆[mul ℝ ℝ] smoothedDensity ν c √u := by
  -- Scaling the signal by `c` is the push-forward by `x ↦ c • x`, which commutes with `∗`.
  have hmap : (μ ∗ ν).map (c • ·) = μ.map (c • ·) ∗ ν.map (c • ·) := by
    have hL : ⇑(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) = (c • ·) := rfl
    rw [← hL, Measure.map_conv_continuousLinearMap]
  have h := smoothedDensity_one_conv_eq_convolution (μ := μ.map (c • ·)) (ν := ν.map (c • ·)) hs hu
  rw [← hmap] at h
  simpa only [smoothedDensity_map_smul, one_mul] using h

/-- **The gradient of the density of a sum** is the convolution of one density with the gradient
of the other: `∇r = p ⋆ ∇q`. -/
theorem gradient_smoothedDensity_conv (hs : 0 < s) (hu : 0 < u) (y : EuclideanSpace ℝ ι) :
    ∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y =
      ∫ t, smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  obtain ⟨M, C, hM, hC⟩ := exists_bound_smoothedDensity ν 1 √u
  rw [smoothedDensity_conv_eq_convolution hs hu]
  exact (integrable_smoothedDensity hs').gradient_convolution_mul_eq_integral_right
    ((contDiff_smoothedDensity hu').of_le (by simp))
    (fun x ↦ (Real.norm_eq_abs _).symm.trans_le (hM x))
    (fun x ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hC x)) y

/-- **The score of a sum.** For every real `θ`, the gradient of the density `r` of `Y₁ + Y₂` is
`∇r(y) = ∫ (θ q(y - t) ∇p(t) + (1 - θ) p(t) ∇q(y - t)) dt`. Dividing by
`r(y) = ∫ p(t) q(y - t) dt`, this says that the score `∇ log r(Y₁ + Y₂)` is the conditional
expectation of `θ ∇ log p(Y₁) + (1 - θ) ∇ log q(Y₂)` given `Y₁ + Y₂`. -/
theorem gradient_smoothedDensity_conv_eq_integral (hs : 0 < s) (hu : 0 < u) (θ : ℝ)
    (y : EuclideanSpace ℝ ι) :
    ∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y =
      ∫ t, θ • (smoothedDensity ν 1 √u (y - t) • ∇ (smoothedDensity μ 1 √s) t) +
        (1 - θ) • (smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t)) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  obtain ⟨-, C, -, hC⟩ := exists_bound_smoothedDensity ν 1 √u
  have hgC (z) : ‖∇ (smoothedDensity ν 1 √u) z‖ ≤ C :=
    (norm_gradient_eq_norm_fderiv _ _).trans_le (hC z)
  obtain ⟨-, D, -, hD⟩ := exists_bound_smoothedDensity μ 1 √s
  -- `∇r = ∇p ⋆ q`, by the same computation with the roles of `μ` and `ν` exchanged.
  have hB := gradient_smoothedDensity_conv (μ := ν) (ν := μ) hu hs y
  rw [Measure.conv_comm ν μ, add_comm u s, ← integral_sub_left_eq_self _ volume y] at hB
  simp only [sub_sub_cancel] at hB
  have h1 : Integrable fun t ↦
      smoothedDensity ν 1 √u (y - t) • ∇ (smoothedDensity μ 1 √s) t :=
    ((integrable_smoothedDensity (μ₀ := ν) (c := 1) hu').comp_sub_left y).smul_bdd D
      (measurable_gradient _).aestronglyMeasurable
      (.of_forall fun t ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hD t))
  have h2 : Integrable fun t ↦
      smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t) :=
    (integrable_smoothedDensity (μ₀ := μ) (c := 1) hs').smul_bdd C
      ((measurable_gradient _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (.of_forall fun t ↦ hgC _)
  rw [integral_add, integral_smul, integral_smul, ← hB, ← gradient_smoothedDensity_conv hs hu y,
    ← add_smul, add_sub_cancel, one_smul]
  exacts [h1.smul θ, h2.smul (1 - θ)]

end Sum

/-! ### Joint continuity -/

/-- **Joint continuity of Gaussian-weighted integrals.** For `g` integrable against the data
measure, `(c, s, y) ↦ ∫ φ_{s²}(y - c • x) • g x dμ₀(x)` is jointly continuous on `{s ≠ 0}`. -/
theorem continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ ι → F}
    (hg : Integrable g μ₀) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
      ∫ x, multivariateGaussianPDFReal 0 (p.2.1 ^ 2 • 1) (p.2.2 - p.1 • x) • g x ∂μ₀)
      {p | p.2.1 ≠ 0} := by
  refine fun p₀ hp₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := exists_eventually_norm_multivariateGaussianPDFReal_smul_one_le (ι := ι)
    (sq_pos_of_ne_zero hp₀) 0
  have hs : ContinuousAt (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ p.2.1 ^ 2) p₀ := by fun_prop
  exact continuousAt_of_dominated
    (.of_forall fun p ↦ ((continuous_multivariateGaussianPDFReal _ _).comp
      (by fun_prop)).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    ((hs.eventually hC).mono fun p hp ↦ .of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _))
    (hg.norm.const_mul C)
    (.of_forall fun x ↦
      (continuousAt_multivariateGaussianPDFReal_sq_smul_one_sub_smul x hp₀).smul
        continuousAt_const)

/-- **Joint continuity of the smoothed density.** For a finite data measure, the smoothed density
`p(c, s, y) = ∫ φ_{s²}(y - c • x) dμ₀(x)` is jointly continuous in `(c, s, y)` on `{s ≠ 0}`. -/
theorem continuousOn_smoothedDensity [IsFiniteMeasure μ₀] :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ smoothedDensity μ₀ p.1 p.2.1 p.2.2)
      {p | p.2.1 ≠ 0} := by
  simpa only [smoothedDensity_apply, smul_eq_mul, mul_one] using
    continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable
      (integrable_const (μ := μ₀) (1 : ℝ))

/-! ### The score -/

/-- For a nonzero finite measure, `log p` has gradient `∇p / p` at every point. -/
theorem hasGradientAt_log_smoothedDensity [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (smoothedDensity μ₀ c s y))
      ((smoothedDensity μ₀ c s y)⁻¹ • gradient (smoothedDensity μ₀ c s) y) y := by
  have h := ((hasGradientAt_smoothedDensity (μ₀ := μ₀) (c := c) hs y).hasFDerivAt.log
    (smoothedDensity_pos hs y).ne')
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, (hasGradientAt_smoothedDensity hs y).gradient]
  exact h

/-- The score of the zero measure vanishes, since its smoothed density does. -/
@[simp]
theorem noisyScore_zero (c s : ℝ) :
    noisyScore (0 : Measure (EuclideanSpace ℝ ι)) c s = 0 := by
  funext y
  simp [noisyScore_apply]

/-- At noise level `0`, the totalized density is constant in the observation, so its score
vanishes. -/
@[simp]
theorem noisyScore_zero_noise
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c : ℝ) :
    noisyScore μ₀ c 0 = 0 := by
  funext y
  simp [noisyScore_apply]

/-- A data measure of infinite mass concentrated in a ball has zero totalized `noisyScore`. -/
theorem noisyScore_eq_zero_of_not_isFiniteMeasure {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (hμ : ¬ IsFiniteMeasure μ₀) :
    noisyScore μ₀ c s = 0 := by
  funext y
  simp [noisyScore_apply, smoothedDensity_eq_zero_of_not_isFiniteMeasure hR hμ]

/-- The score is measurable, for every measure and every signal and noise level. -/
@[fun_prop]
theorem measurable_noisyScore (μ₀ : Measure (EuclideanSpace ℝ ι)) (c s : ℝ) :
    Measurable (noisyScore μ₀ c s) :=
  measurable_gradient fun y ↦ Real.log (smoothedDensity μ₀ c s y)

/-- **The score is `∇p / p`.** -/
theorem noisyScore_eq_inv_smul_gradient [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = (smoothedDensity μ₀ c s y)⁻¹ • gradient (smoothedDensity μ₀ c s) y :=
  (hasGradientAt_log_smoothedDensity hs y).gradient

/-- Multiplying the noisy score by the smoothed density recovers the gradient of that density. -/
theorem smoothedDensity_smul_noisyScore [IsFiniteMeasure μ₀] (hs : s ≠ 0) (x : EuclideanSpace ℝ ι) :
    smoothedDensity μ₀ c s x • noisyScore μ₀ c s x = gradient (smoothedDensity μ₀ c s) x := by
  by_cases hμ : μ₀ = 0
  · subst hμ
    simp [smoothedDensity_zero, noisyScore_zero, gradient]
  · have : NeZero μ₀ := ⟨hμ⟩
    rw [noisyScore_eq_inv_smul_gradient hs, smul_smul,
      mul_inv_cancel₀ (smoothedDensity_pos hs x).ne', one_smul]

/-- **The score, explicitly:**
`∇ log p(y) = -(1/s²) p(y)⁻¹ ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`. This holds for every finite
measure and every noise level: for `μ₀ = 0` or `s = 0` both sides vanish. -/
theorem noisyScore_eq_integral [IsFiniteMeasure μ₀] (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = -(s ^ 2)⁻¹ • (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀ := by
  rcases eq_or_ne μ₀ 0 with rfl | hμ
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have := NeZero.mk hμ
  rw [noisyScore_eq_inv_smul_gradient hs, gradient_smoothedDensity hs, smul_comm]

/-! ### A point mass -/

/-- For a point mass the smoothed density is the translated Gaussian density. -/
@[simp]
theorem smoothedDensity_dirac (x₀ : EuclideanSpace ℝ ι) (c s : ℝ) (y : EuclideanSpace ℝ ι) :
    smoothedDensity (Measure.dirac x₀) c s y =
      multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x₀) := by
  rw [smoothedDensity_apply, integral_dirac]

/-- For a point mass `δ_{x₀}` the score is that of `N(c • x₀, s² • 1)`: `-(y - c • x₀) / s²`. -/
theorem noisyScore_dirac (x₀ : EuclideanSpace ℝ ι) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    noisyScore (Measure.dirac x₀) c s y = -(s ^ 2)⁻¹ • (y - c • x₀) := by
  rw [noisyScore_eq_integral, integral_dirac, smoothedDensity_dirac, smul_smul (_ : ℝ)⁻¹,
    inv_mul_cancel₀ (multivariateGaussianPDFReal_pos
      (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _).ne', one_smul]

/-! ### A Gaussian law -/

/-- **Smoothing a Gaussian law.** For a positive semidefinite `S` and `s ≠ 0`, the density of
`c • X + s • Z` with `X ∼ N(m, S)` is the density of `N(c • m, c² S + s² • 1)`. -/
theorem smoothedDensity_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hs : s ≠ 0) :
    smoothedDensity (multivariateGaussian m S) c s =
      multivariateGaussianPDFReal (c • m) (c ^ 2 • S + s ^ 2 • 1) := by
  -- Scaling the data by `c` reduces to the signal level `1`, for the law `N(c • m, c² S)`.
  have hmap :
      (multivariateGaussian m S).map (c • ·) = multivariateGaussian (c • m) (c ^ 2 • S) := by
    simpa only [zero_add] using map_add_smul_multivariateGaussian m hS 0 c
  have hcS : (c ^ 2 • S).PosSemidef := hS.smul (sq_nonneg c)
  have hS' : (c ^ 2 • S + s ^ 2 • 1).PosDef := hcS.posDef_add_smul_one (by positivity)
  rw [← one_mul c, ← smoothedDensity_map_smul, hmap, one_mul]
  have hlaw : (volume.withDensity fun y ↦
      ENNReal.ofReal (smoothedDensity (multivariateGaussian (c • m) (c ^ 2 • S)) 1 s y)) =
        volume.withDensity fun y ↦
          ENNReal.ofReal (multivariateGaussianPDFReal (c • m) (c ^ 2 • S + s ^ 2 • 1) y) := by
    rw [← conv_multivariateGaussian_eq_withDensity_smoothedDensity hs,
      multivariateGaussian_conv_multivariateGaussian _ _ hcS
        (Matrix.PosSemidef.one.smul (sq_nonneg s)), add_zero,
      multivariateGaussian_eq_withDensity hS', multivariateGaussianPDF_def]
  -- Both densities are continuous, so their almost everywhere equality is equality.
  refine ((contDiff_smoothedDensity hs).continuous.ae_eq_iff_eq volume
    (continuous_multivariateGaussianPDFReal _ _)).1 ?_
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).1 hlaw]
    with y hy
  exact (ENNReal.ofReal_eq_ofReal_iff (smoothedDensity_nonneg _ _ _ _)
    (multivariateGaussianPDFReal_nonneg _ _ _)).1 hy

/-- For `X ∼ N(m, S)` the score of `c • X + s • Z` is that of `N(c • m, c² S + s² • 1)`:
`-(c² S + s² • 1)⁻¹ (y - c • m)`. -/
theorem noisyScore_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    noisyScore (multivariateGaussian m S) c s y =
      -(c ^ 2 • S + s ^ 2 • 1)⁻¹.toEuclideanLin (y - c • m) := by
  rw [noisyScore_apply, smoothedDensity_multivariateGaussian m hS hs]
  exact (hasGradientAt_log_multivariateGaussianPDFReal
    ((hS.smul (sq_nonneg c)).posDef_add_smul_one (by positivity)) (c • m) y).gradient

/-! ### A symmetric two-point law -/

section TwoPoint

open scoped RealInnerProductSpace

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

end TwoPoint

end TauCeti.Probability
