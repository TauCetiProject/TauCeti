/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser
public import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Kernel.Randomization

/-!
# Tweedie's formula as a conditional expectation

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι`, let `Z` be a standard Gaussian vector independent
of `X`, and observe `Y = c • X + s • Z` with `s ≠ 0`. Write `φ_{s²}` for the density of
`N(0, s² • 1)` and `p = smoothedDensity μ₀ c s` for the density of `Y`. Given `Y = y`, the law of
`X` is the *Gaussian posterior*

`gaussianPosterior μ₀ c s y = μ₀` reweighted by `x ↦ φ_{s²}(y - c • x) / p(y)`.

This file proves that this kernel is the Bayesian posterior of the Gaussian observation kernel
`gaussianKernel c (s ^ 2)` for the prior `μ₀`, and the conditional distribution of `X` given `Y`.
No moment assumption on `μ₀` is needed. Conditional expectations given `Y` of integrable
functions of `(Y, X)` are therefore integrals against it, and the mean of the posterior is the
denoiser of `TauCeti.Probability.ScoreBasedDiffusion.Denoiser`. Combined with the pointwise
formulas there, this gives Tweedie's formula as an almost sure identity of conditional
expectations:

* (noise form) `E[Z | Y] = -s ∇ log p(Y)`, for every law `μ₀`;
* (first order) `E[X | Y] = c⁻¹ (Y + s² ∇ log p(Y))`, for integrable `X` and `c ≠ 0`;
* (second order) with `W = X - E[X | Y]`, the conditional covariance is
  `E[W ⊗ W | Y] = (s² / c²) (1 + s² D(∇ log p)(Y))`, for integrable `X` and `c ≠ 0`.

No second moment of `X` is needed for the second-order formula: `W` is `-(s / c)` times the error
`Z - E[Z | Y]` of the noise form, which is square integrable because `Z` is.

The noise form writes the score of the law of `Y` as a conditional expectation of the noise,
`∇ log p(Y) = E[-Z / s | Y]`; this is the identity behind denoising score matching.

## Main definitions

* `TauCeti.Probability.gaussianPosterior μ₀ c s`: the posterior kernel
  `y ↦ μ₀.withDensity (x ↦ φ_{s²}(y - c • x) / p(y))`.

## Main results

* `TauCeti.Probability.hasLaw_prodMk_compProd_gaussianKernel`: `(X, Y)` has law
  `μ₀ ⊗ₘ gaussianKernel c (s ^ 2)`.
* `TauCeti.Probability.compProd_gaussianPosterior`: Bayes' rule, the joint law of `(Y, X)` is
  the law of `Y` composed with the Gaussian posterior.
* `TauCeti.Probability.gaussianPosterior_ae_eq_posterior`: the Gaussian posterior is Mathlib's
  posterior `(gaussianKernel c (s ^ 2))†μ₀`.
* `TauCeti.Probability.condDistrib_ae_eq_gaussianPosterior`: it is the conditional distribution
  of `X` given `c • X + s • Z`.
* `TauCeti.Probability.condExp_ae_eq_integral_gaussianPosterior`: conditional expectations given
  `Y` are posterior integrals.
* `TauCeti.Probability.condExp_ae_eq_denoiser`: `E[X | Y] = m(Y)` for integrable `X`, with `m` the
  denoiser.
* `TauCeti.Probability.tweedie_noise`: `E[Z | Y] = -s ∇ log p(Y)`.
* `TauCeti.Probability.tweedie`: `E[X | Y] = c⁻¹ (Y + s² ∇ log p(Y))`.
* `TauCeti.Probability.tweedie_covariance`: `E[W ⊗ W | Y] = (s² / c²) (1 + s² D(∇ log p)(Y))`.

## References

* H. Robbins, *An empirical Bayes approach to statistics*, Proc. Third Berkeley Symp. Math.
  Statist. Probab. **1** (1956), 157–163, equations (44)–(46), credited there to Tweedie.
* B. Efron, *Tweedie's formula and selection bias*, J. Amer. Statist. Assoc. **106** (2011),
  1602–1614, equations (1.3), (1.4) and (2.8).
* P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Comput.
  **23** (2011), 1661–1674, for the noise form in denoising score matching.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Gaussian posterior kernel -/

/-- The **Gaussian posterior**: given the observation `y` of `c • X + s • Z`, with `X ∼ μ₀` and an
independent standard Gaussian vector `Z`, the law `μ₀` reweighted by the likelihood ratio
`x ↦ φ_{s²}(y - c • x) / p(y)`, where `φ_{s²}` is the density of `N(0, s² • 1)` and
`p = smoothedDensity μ₀ c s`. For a finite nonzero `μ₀` and `s ≠ 0` it is a Markov kernel
(`TauCeti.Probability.isMarkovKernel_gaussianPosterior`), the posterior of the Gaussian
observation kernel (`TauCeti.Probability.gaussianPosterior_ae_eq_posterior`). -/
def gaussianPosterior (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c s : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  Kernel.withDensity (Kernel.const _ μ₀) fun y x ↦
    ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
      smoothedDensity μ₀ c s y)

variable {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}

/-- The posterior weight is jointly measurable. -/
private theorem measurable_posteriorWeight [SFinite μ₀] :
    Measurable (Function.uncurry fun (y x : EuclideanSpace ℝ ι) ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
        smoothedDensity μ₀ c s y)) :=
  (((measurable_multivariateGaussianPDFReal _ _).comp
    (measurable_fst.sub (measurable_snd.const_smul c))).div
      ((measurable_smoothedDensity μ₀ c s).comp measurable_fst)).ennreal_ofReal

/-- The Gaussian posterior at `y` is `μ₀` reweighted by `x ↦ φ_{s²}(y - c • x) / p(y)`. -/
theorem gaussianPosterior_apply [SFinite μ₀] (y : EuclideanSpace ℝ ι) :
    gaussianPosterior μ₀ c s y = μ₀.withDensity fun x ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
        smoothedDensity μ₀ c s y) := by
  rw [gaussianPosterior, Kernel.withDensity_apply _ measurable_posteriorWeight, Kernel.const_apply]

/-- **Integrals against the Gaussian posterior:**
`∫ g dπ_y = p(y)⁻¹ ∫ φ_{s²}(y - c • x) g(x) dμ₀(x)`, with no integrability assumption on `g`. -/
theorem integral_gaussianPosterior [SFinite μ₀] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (y : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → F) :
    ∫ x, g x ∂gaussianPosterior μ₀ c s y = (smoothedDensity μ₀ c s y)⁻¹ •
      ∫ x, multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) • g x ∂μ₀ := by
  rw [gaussianPosterior_apply, integral_withDensity_eq_integral_toReal_smul
    (measurable_posteriorWeight.of_uncurry_left (x := y))
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _)
    (smoothedDensity_nonneg _ _ _ _)), div_eq_inv_mul, mul_smul]

/-- **The mean of the Gaussian posterior is the denoiser.** -/
@[simp]
theorem integral_id_gaussianPosterior [SFinite μ₀] (y : EuclideanSpace ℝ ι) :
    ∫ x, x ∂gaussianPosterior μ₀ c s y = denoiser μ₀ c s y := by
  rw [integral_gaussianPosterior, denoiser_def]

/-- The Gaussian posterior of a finite nonzero measure is a Markov kernel. -/
theorem isMarkovKernel_gaussianPosterior [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0) :
    IsMarkovKernel (gaussianPosterior μ₀ c s) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  have hp := smoothedDensity_pos (μ₀ := μ₀) (c := c) hs y
  rw [gaussianPosterior_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_multivariateGaussianPDFReal_sub_smul hs y).div_const _)
      (.of_forall fun _ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) hp.le),
    integral_div, ← smoothedDensity_apply, div_self hp.ne', ENNReal.ofReal_one]

/-- The Gaussian posterior of a finite measure is a finite kernel. -/
private theorem isFiniteKernel_gaussianPosterior [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    IsFiniteKernel (gaussianPosterior μ₀ c s) := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · refine ⟨⟨0, ENNReal.zero_lt_top, fun y ↦ ?_⟩⟩
    simp [gaussianPosterior_apply]
  · have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
    infer_instance

/-- The Gaussian observation kernel at `x` gives the set `A` the mass
`∫_A φ_{s²}(y - c • x) dy`. -/
private theorem gaussianKernel_apply_eq_setLIntegral (hs : s ≠ 0) (x : EuclideanSpace ℝ ι)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    gaussianKernel c (s ^ 2) x A =
      ∫⁻ y in A, ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) := by
  have hs2 : 0 < s ^ 2 := by positivity
  rw [gaussianKernel_apply, multivariateGaussian_smul_one_eq_withDensity_heatKernel hs2,
    multivariateGaussianPDFReal_zero_smul_one hs2, withDensity_apply _ hA]

/-- On a product set `A ×ˢ B`, the law of `Y` composed with the posterior gives
`∫_A ∫_B φ_{s²}(y - c • x) dμ₀(x) dy`. -/
private theorem compProd_gaussianPosterior_apply_prod [IsFiniteMeasure μ₀] [NeZero μ₀]
    (hs : s ≠ 0) {A B : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((gaussianKernel c (s ^ 2) ∘ₘ μ₀) ⊗ₘ gaussianPosterior μ₀ c s) (A ×ˢ B) =
      ∫⁻ y in A, ∫⁻ x in B,
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) ∂μ₀ := by
  have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  have hY : gaussianKernel c (s ^ 2) ∘ₘ μ₀ =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y) := by
    rw [← bind_multivariateGaussian_eq_withDensity_smoothedDensity hs]
    exact congrArg μ₀.bind (funext (gaussianKernel_apply c (s ^ 2)))
  rw [Measure.compProd_apply_prod hA hB, hY, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_smoothedDensity μ₀ c s).ennreal_ofReal
      ((gaussianPosterior μ₀ c s).measurable_coe hB)]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  have hp := smoothedDensity_pos (μ₀ := μ₀) (c := c) hs y
  rw [Pi.mul_apply, gaussianPosterior_apply, withDensity_apply _ hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

/-- **Bayes' rule for the Gaussian observation model.** Drawing `X ∼ μ₀` and then
`Y ∼ N(c • X, s² • 1)` gives the same joint law as drawing `Y` from its marginal and then `X` from
the Gaussian posterior at `Y`. -/
theorem compProd_gaussianPosterior [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    (gaussianKernel c (s ^ 2) ∘ₘ μ₀) ⊗ₘ gaussianPosterior μ₀ c s =
      (μ₀ ⊗ₘ gaussianKernel c (s ^ 2)).map Prod.swap := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · simp
  have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [compProd_gaussianPosterior_apply_prod hs hA hB,
    Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, lintegral_lintegral_swap (by fun_prop)]
  exact setLIntegral_congr_fun hB fun x _ ↦ (gaussianKernel_apply_eq_setLIntegral hs x hA).symm

/-- **The Gaussian posterior is the Bayesian posterior** of the Gaussian observation kernel for
the prior `μ₀`, up to a null set for the law of the observation. -/
theorem gaussianPosterior_ae_eq_posterior [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    gaussianPosterior μ₀ c s =ᵐ[gaussianKernel c (s ^ 2) ∘ₘ μ₀] (gaussianKernel c (s ^ 2))†μ₀ :=
  have := isFiniteKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  ae_eq_posterior_of_compProd_eq (compProd_gaussianPosterior hs)

/-! ### The Gaussian observation model -/

section Observation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}

/-- **The joint law of a point and its Gaussian observation.** If `X` has law `μ₀` and `Z` is a
standard Gaussian vector independent of `X`, then `(X, c • X + s • Z)` has law
`μ₀ ⊗ₘ gaussianKernel c (s ^ 2)`. -/
theorem hasLaw_prodMk_compProd_gaussianKernel (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) :
    HasLaw (fun ω ↦ (X ω, c • X ω + s • Z ω)) (μ₀ ⊗ₘ gaussianKernel c (s ^ 2)) P := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  have hXZlaw := hXZ.hasLaw_prod hX hZ
  have h := (hasLaw_map (P := μ₀.prod (stdGaussian (EuclideanSpace ℝ ι)))
    (X := fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (q.1, c • q.1 + s • q.2))
    (by fun_prop)).comp hXZlaw
  rw [Kernel.map_prod_eq_compProd_of_map (gaussianKernel c (s ^ 2)) _
    (fun x z ↦ c • x + s • z) (by fun_prop) fun x ↦ ?_, Function.comp_def] at h
  · exact h
  rw [gaussianKernel_apply, EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]

/-- **The posterior law of the signal.** If `X` has law `μ₀` and `Z` is a standard Gaussian vector
independent of `X`, then for `s ≠ 0` the conditional distribution of `X` given
`c • X + s • Z = y` is the Gaussian posterior at `y`, for almost every `y`. -/
theorem condDistrib_ae_eq_gaussianPosterior [IsFiniteMeasure P] [SFinite μ₀] (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hs : s ≠ 0) :
    condDistrib X (fun ω ↦ c • X ω + s • Z ω) P =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω]
      gaussianPosterior μ₀ c s := by
  have := hX.isFiniteMeasure_iff.1 inferInstance
  have := isFiniteKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  have hjoint := (hasLaw_prodMk_compProd_gaussianKernel (c := c) (s := s) hX hZ hXZ).map_eq
  have hXa := hX.aemeasurable
  have hYa : AEMeasurable (fun ω ↦ c • X ω + s • Z ω) P :=
    (hXa.const_smul c).add (hZ.aemeasurable.const_smul s)
  have hY : P.map (fun ω ↦ c • X ω + s • Z ω) = gaussianKernel c (s ^ 2) ∘ₘ μ₀ := by
    rw [← Measure.snd_compProd μ₀, ← hjoint, Measure.snd_map_prodMk₀ hXa hYa]
  refine condDistrib_ae_eq_of_measure_eq_compProd hYa hXa ?_
  rw [hY, compProd_gaussianPosterior hs, ← hjoint,
    AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hXa.prodMk hYa)]
  simp only [Function.comp_def, Prod.swap_prod_mk]

/-- **Conditional expectations given a Gaussian observation are posterior integrals.** If `X` has
law `μ₀`, `Z` is a standard Gaussian vector independent of `X`, both are measurable and `s ≠ 0`,
then for every strongly measurable `f` with `f (Y, X)` integrable, where `Y = c • X + s • Z`,
`E[f (Y, X) | Y] = ∫ f (Y, x) dπ_Y(x)` almost surely, with `π` the Gaussian posterior; by
`TauCeti.Probability.integral_gaussianPosterior` the right side is
`p(Y)⁻¹ ∫ φ_{s²}(Y - c • x) f (Y, x) dμ₀(x)`. -/
theorem condExp_ae_eq_integral_gaussianPosterior [SFinite μ₀] (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z)
    (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun ω ↦ f (c • X ω + s • Z ω, X ω)) P) :
    P[fun ω ↦ f (c • X ω + s • Z ω, X ω) | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
      inferInstance] =ᵐ[P]
      fun ω ↦ ∫ x, f (c • X ω + s • Z ω, x) ∂gaussianPosterior μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ c • X ω + s • Z ω := by fun_prop
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hYm hXm.aemeasurable hf hfi,
    ae_of_ae_map hYm.aemeasurable (condDistrib_ae_eq_gaussianPosterior hX hZ hXZ hs)]
    with ω h hω
  rw [h, hω]

/-- **The posterior mean.** If `X` is integrable with law `μ₀`, `Z` is a standard Gaussian vector
independent of `X`, both are measurable and `s ≠ 0`, then `E[X | c • X + s • Z]` is almost surely
the denoiser at the observation. This holds for every signal level `c`, including `c = 0`. -/
theorem condExp_ae_eq_denoiser (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z)
    (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) (hXi : Integrable X P) :
    P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ denoiser μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  exact (condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs (f := Prod.snd)
    measurable_snd.stronglyMeasurable hXi).trans
      (.of_forall fun _ ↦ integral_id_gaussianPosterior _)

/-- **Tweedie's formula, noise form.** If `X` has law `μ₀`, `Z` is a standard Gaussian vector
independent of `X`, both are measurable and `s ≠ 0`, then the conditional expectation of the
noise given the observation `Y = c • X + s • Z` is `E[Z | Y] = -s ∇ log p(Y)` almost surely, with
`p` the density of `Y`. No moment assumption on `μ₀` is needed. -/
theorem tweedie_noise (hX : HasLaw X μ₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) :
    P[Z | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ -s • noisyScore μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  -- The noise is a function of the observation and the signal: `Z = s⁻¹ • (Y - c • X)`.
  have hZY : (fun ω ↦ s⁻¹ • (c • X ω + s • Z ω - c • X ω)) = Z := by
    funext ω
    rw [add_sub_cancel_left, inv_smul_smul₀ hs]
  have h := condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs
    (f := fun q ↦ s⁻¹ • (q.1 - c • q.2)) (by fun_prop)
    (hZY ▸ hZ.integrable IsGaussian.integrable_id)
  rw [hZY] at h
  refine h.trans (.of_forall fun ω ↦ ?_)
  have hcoef : -s * -(s ^ 2)⁻¹ = s⁻¹ := by field_simp
  dsimp only
  rw [integral_gaussianPosterior]
  simp_rw [smul_comm _ s⁻¹]
  rw [integral_smul, noisyScore_eq_integral hs, smul_smul (-s), hcoef, smul_comm]

/-- **Tweedie's formula.** If `X` is integrable with law `μ₀`, `Z` is a standard Gaussian vector
independent of `X`, both are measurable, `c ≠ 0` and `s ≠ 0`, then the conditional expectation of
the signal given the observation `Y = c • X + s • Z` is `E[X | Y] = c⁻¹ (Y + s² ∇ log p(Y))`
almost surely, with `p` the density of `Y`. -/
theorem tweedie (hX : HasLaw X μ₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X) (hZm : Measurable Z) (hc : c ≠ 0) (hs : s ≠ 0)
    (hXi : Integrable X P) :
    P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ c⁻¹ • (c • X ω + s • Z ω + s ^ 2 • noisyScore μ₀ c s (c • X ω + s • Z ω)) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  refine (condExp_ae_eq_denoiser hX hZ hXZ hXm hZm hs hXi).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [noisyScore_eq_denoiser hs, smul_inv_smul₀ (pow_ne_zero 2 hs), add_sub_cancel,
    inv_smul_smul₀ hc]

/-- **Tweedie's formula, second order.** If `X` is integrable with law `μ₀`, `Z` is a standard
Gaussian vector independent of `X`, both are measurable, `c ≠ 0` and `s ≠ 0`, then with
`Y = c • X + s • Z` and `W = X - E[X | Y]` the conditional covariance of `X` given `Y` is
`E[W ⊗ W | Y] = (s² / c²) (1 + s² D(∇ log p)(Y))` almost surely, where `p` is the density of `Y`
and `W ⊗ W = rankOne ℝ W W` is the operator `v ↦ ⟪W, v⟫ • W`. No second moment of `X` is
assumed. -/
theorem tweedie_covariance (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hc : c ≠ 0) (hs : s ≠ 0) (hXi : Integrable X P) :
    P[fun ω ↦ rankOne ℝ
        (X ω - P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] ω)
        (X ω - P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] ω) |
      MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ (s ^ 2 / c ^ 2) •
        (1 + s ^ 2 • fderiv ℝ (noisyScore μ₀ c s) (c • X ω + s • Z ω)) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  set Y := fun ω ↦ c • X ω + s • Z ω with hY
  set W := fun ω ↦ X ω - denoiser μ₀ c s (Y ω) with hW
  -- The error of the denoiser is `-(s / c)` times the error `Z + s ∇ log p(Y)` of predicting
  -- the noise, which is square integrable by the noise form of Tweedie's formula.
  have hWZ : W = fun ω ↦ (-(s / c)) • (Z ω + s • noisyScore μ₀ c s (Y ω)) := by
    funext ω
    rw [hW, hY]
    dsimp only
    rw [noisyScore_eq_denoiser hs, smul_smul s, show s * (s ^ 2)⁻¹ = s⁻¹ by field_simp]
    match_scalars <;> field_simp
    ring
  have hscore : MemLp (fun ω ↦ s • noisyScore μ₀ c s (Y ω)) 2 P := by
    refine ((hZ.memLp IsGaussian.memLp_two_id).condExp (m := MeasurableSpace.comap Y inferInstance)
      one_le_two).neg.ae_eq ?_
    filter_upwards [tweedie_noise hX hZ hXZ hXm hZm hs] with ω hω
    rw [Pi.neg_apply, hω, neg_smul, neg_neg]
  have hW2 : MemLp W 2 P := by
    rw [hWZ]
    exact ((hZ.memLp IsGaussian.memLp_two_id).add hscore).const_smul (-(s / c))
  have hrk : Continuous fun z : EuclideanSpace ℝ ι ↦ rankOne ℝ z z := by
    simp only [rankOne_def]
    fun_prop
  have hWW : Integrable (fun ω ↦ rankOne ℝ (W ω) (W ω)) P := by
    refine ((memLp_two_iff_integrable_sq_norm hW2.aestronglyMeasurable).1 hW2).mono'
      (hrk.comp_aestronglyMeasurable hW2.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [norm_rankOne, sq]
  have h := condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs
    (f := fun q ↦ rankOne ℝ (q.2 - denoiser μ₀ c s q.1) (q.2 - denoiser μ₀ c s q.1))
    (hrk.comp_stronglyMeasurable
      (measurable_snd.sub ((measurable_denoiser μ₀ c s).comp measurable_fst)).stronglyMeasurable)
    hWW
  refine (condExp_congr_ae ?_).trans (h.trans (.of_forall fun ω ↦ ?_))
  · filter_upwards [condExp_ae_eq_denoiser hX hZ hXZ hXm hZm hs hXi] with ω hω
    rw [hω]
  · dsimp only
    rw [integral_gaussianPosterior, ← posteriorCov_def, (hasFDerivAt_noisyScore hs _).fderiv,
      smul_inv_smul₀ (pow_ne_zero 2 hs), ← ContinuousLinearMap.one_def, add_sub_cancel, smul_smul,
      show s ^ 2 / c ^ 2 * (c ^ 2 / s ^ 2) = 1 by field_simp, one_smul]

end Observation

end TauCeti.Probability
