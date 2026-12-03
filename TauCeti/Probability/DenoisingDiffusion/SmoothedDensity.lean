/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.HeatKernel

import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Gaussian.Isotropic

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
* `TauCeti.Probability.hasLaw_smoothedDensity`: `Y = c • X + s • Z` has density `p`.
* `TauCeti.Probability.smoothedDensity_pos` and `TauCeti.Probability.contDiff_smoothedDensity`:
  `p` is positive and `C^∞`.
* `TauCeti.Probability.iteratedFDeriv_smoothedDensity`: every derivative of `p` is taken under
  the integral sign.
* `TauCeti.Probability.fderiv_smoothedDensity` and
  `TauCeti.Probability.laplacian_smoothedDensity`: the derivative and Laplacian of `p` are the
  mixtures of the heat-kernel derivative and Laplacian.
* `TauCeti.Probability.hasGradientAt_smoothedDensity`: the gradient formula for `p`.
* `TauCeti.Probability.noisyScore_eq_inv_smul_gradient` and
  `TauCeti.Probability.noisyScore_eq_integral`: the score is `∇p / p`, explicitly
  `-(1/s²) p(y)⁻¹ ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`.
* `TauCeti.Probability.smoothedDensity_dirac` and `TauCeti.Probability.noisyScore_dirac`: for a
  point mass `μ₀ = δ_{x₀}`, `p = φ_{s²}(· - c • x₀)` and the score is `-(y - c • x₀) / s²`.

## References

* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  1602–1614, equation (1.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace Laplacian
open scoped ENNReal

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

/-- At noise level `0`, the Gaussian weight is constant, so the smoothed density is the
real mass times the zero-covariance Gaussian weight at the origin. -/
@[simp]
theorem _root_.MeasureTheory.Measure.smoothedDensity_zero_noise
    (μ₀ : Measure (EuclideanSpace ℝ ι)) (c : ℝ)
    (y : EuclideanSpace ℝ ι) : smoothedDensity μ₀ c 0 y =
    μ₀.real Set.univ * multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) ((0 : ℝ) • 1) 0 := by
  rw [smoothedDensity_apply, ← smul_eq_mul, ← integral_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [multivariateGaussianPDFReal_smul, inv_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]

/-- A radius bounding a norm eventually along a nontrivial filter is nonnegative. -/
theorem _root_.Filter.Eventually.nonneg_of_norm_le {α E : Type*} [SeminormedAddGroup E]
    {l : Filter α} [l.NeBot] {f : α → E} {R : ℝ} (h : ∀ᶠ x in l, ‖f x‖ ≤ R) : 0 ≤ R :=
  Filter.eventually_const.mp (h.mono fun x hx ↦ (norm_nonneg (f x)).trans hx)

/-- A data measure of infinite mass concentrated in a ball has zero totalized
`smoothedDensity`. -/
theorem smoothedDensity_eq_zero_of_not_isFiniteMeasure {R : ℝ}
    (hR : ∀ᵐ x ∂μ₀, ‖x‖ ≤ R) (hμ : ¬ IsFiniteMeasure μ₀)
    (y : EuclideanSpace ℝ ι) : smoothedDensity μ₀ c s y = 0 := by
  by_cases hs : s = 0
  · have hmass : μ₀.real Set.univ = 0 := by
      rw [Measure.real, not_isFiniteMeasure_iff.mp hμ, ENNReal.toReal_top]
    rw [hs, μ₀.smoothedDensity_zero_noise, hmass, zero_mul]
  rw [smoothedDensity_apply]
  refine integral_undef fun hi ↦ hμ ?_
  have : NeZero μ₀ := ⟨fun h ↦ hμ (by rw [h]; infer_instance)⟩
  have hR₀ : 0 ≤ R := hR.nonneg_of_norm_le
  let p (a : EuclideanSpace ℝ ι) := multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • a)
  have hball : (Metric.closedBall (0 : EuclideanSpace ℝ ι) R).Nonempty :=
    Metric.nonempty_closedBall.mpr hR₀
  have hφ : Continuous (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) (s ^ 2 • 1)) :=
    (contDiff_multivariateGaussianPDFReal_smul_one (n := 0) (by positivity) 0).continuous
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMinOn
    hball (hφ.comp (by fun_prop) |>.continuousOn : ContinuousOn p _)
  have ha₀ : 0 < p a := multivariateGaussianPDFReal_pos
    (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _
  apply (integrable_const_iff_isFiniteMeasure ha₀.ne').mp
  refine hi.mono' aestronglyMeasurable_const ?_
  filter_upwards [hR] with a' ha'
  rw [Real.norm_of_nonneg ha₀.le]
  exact isMinOn_iff.mp ha a' (by simpa only [Metric.mem_closedBall, dist_zero_right] using ha')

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

/-- The smoothed density is measurable, for every `s`. -/
@[fun_prop]
theorem measurable_smoothedDensity (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c s : ℝ) :
    Measurable (smoothedDensity μ₀ c s) := by
  rw [funext (smoothedDensity_apply μ₀ c s)]
  have h : Measurable fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal 0 (s ^ 2 • 1) (q.1 - c • q.2) := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ₀)).measurable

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

end Smoothness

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
theorem _root_.MeasureTheory.Measure.noisyScore_zero_noise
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

/-- **The score is `∇p / p`.** -/
theorem noisyScore_eq_inv_smul_gradient [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = (smoothedDensity μ₀ c s y)⁻¹ • gradient (smoothedDensity μ₀ c s) y :=
  (hasGradientAt_log_smoothedDensity hs y).gradient

/-- **The score, explicitly:**
`∇ log p(y) = -(1/s²) p(y)⁻¹ ∫ φ_{s²}(y - c • x) (y - c • x) dμ₀(x)`. -/
theorem noisyScore_eq_integral [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    noisyScore μ₀ c s y = -(s ^ 2)⁻¹ • (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • (y - c • x) ∂μ₀ := by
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
  rw [noisyScore_eq_integral hs, integral_dirac, smoothedDensity_dirac, smul_smul (_ : ℝ)⁻¹,
    inv_mul_cancel₀ (multivariateGaussianPDFReal_pos
      (Matrix.PosDef.one.smul (by positivity : 0 < s ^ 2)).det_pos _ _).ne', one_smul]

end TauCeti.Probability
