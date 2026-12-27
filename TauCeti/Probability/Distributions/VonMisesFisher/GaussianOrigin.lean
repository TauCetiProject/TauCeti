/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic

import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.Probability.Kernel.Composition.Tilted

/-!
# Gaussian origin of the von Mises–Fisher distribution

For a Gaussian vector `X = ν + σ Z` in a finite-dimensional real inner product space `E` with
standard Gaussian noise `Z` and nonzero scale `σ`, conditioning on the radius `‖X‖ = r` yields the
von Mises–Fisher law on the unit sphere with natural parameter `(r / σ ^ 2) • ν`. Equivalently,
the joint law of `(‖X‖, sphereDirection e X)` is the composition-product of the radial law of `‖X‖`
with the Markov kernel `TauCeti.Probability.vmfDirectionKernel ν σ`.

The proof works through a general disintegration identity for exponentially tilted radial laws:
whenever a measure `μ` on `E` has independent uniform direction and radius, tilting `μ` by
`x ↦ ⟪θ, x⟫` produces a joint law of `(‖x‖, sphereDirection e x)` equal to the tilted radius law
composed with `vmfDirectionKernel θ 1` (`TauCeti.Probability.map_norm_sphereDirection_tilted`).
For an isotropic Gaussian `X = ν + σ Z` with `σ ≠ 0`, the Cameron–Martin formula identifies the law
of `X` with the tilt of `σ Z` by `x ↦ ⟪(σ ^ 2)⁻¹ • ν, x⟫`, and polar factorization of `σ Z` gives
the headline identity `TauCeti.Probability.map_norm_sphereDirection_gaussian` in every positive
dimension (including `d = 1` and negative `σ`).

## Main definitions

* `TauCeti.Probability.vmfDirectionKernel`: the kernel `r ↦ vonMisesFisherNaturalMeasure
  ((r / σ ^ 2) • ν)` from `ℝ` to `sphere (0 : E) 1`.

## Main results

* `TauCeti.Probability.map_norm_sphereDirection_tilted` and
  `TauCeti.Probability.map_norm_sphereDirection_withDensity_norm_tilted`: polar disintegration of
  any exponentially tilted radial law.
* `TauCeti.Probability.map_add_smul_stdGaussian_eq_withDensity` and
  `TauCeti.Probability.map_add_smul_stdGaussian_eq_tilted`: the law of `ν + σ Z` as a density and
  exponential tilt of `σ Z`.
* `TauCeti.Probability.map_norm_sphereDirection_gaussian`: the joint law of
  `(‖X‖, sphereDirection e X)` for `X = ν + σ Z` (`σ ≠ 0`) is the law of `‖X‖` composed with
  `vmfDirectionKernel ν σ`.
* `TauCeti.Probability.map_norm_gaussian_eq_withDensity_chiMeasure`: the radial marginal of
  `ν + σ Z` as a weighted chi law.
* `TauCeti.Probability.map_sphereDirection_gaussian_eq_comp`: the directional (projected normal)
  marginal as a mixture of von Mises–Fisher laws.
* `TauCeti.Probability.condDistrib_sphereDirection_norm_gaussian` and
  `TauCeti.Probability.condDistrib_sphereDirection_norm_gaussian_ae_eq_vonMisesFisherMeasure`:
  regular conditional distribution of `sphereDirection e X` given `‖X‖`, in natural-parameter and
  direction/concentration forms.
* `TauCeti.Probability.map_norm_sphereDirection_multivariateGaussian_smul_one` and
  `ProbabilityTheory.HasLaw.condDistrib_sphereDirection_norm_multivariateGaussian_smul_one`:
  isotropic multivariate Gaussian forms on `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.HasLaw.map_norm_sphereDirection_gaussian`,
  `ProbabilityTheory.HasLaw.condDistrib_sphereDirection_norm_gaussian`, and
  `ProbabilityTheory.HasLaw.condDistrib_sphereDirection_norm_add_smul_stdGaussian`: random-vector
  companions.

## References

* K. Hornik and B. Grün, *movMF: an R package for fitting mixtures of von Mises–Fisher
  distributions*, J. Stat. Softw. 58 (2014), no. 10, Section 1.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley (2000), Section 9.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The kernel sending a radius `r` to the von Mises–Fisher law with natural parameter
`(r / σ ^ 2) • ν`. It is a Markov kernel in positive dimension and the zero kernel in dimension
zero. -/
def vmfDirectionKernel (ν : E) (σ : ℝ) : Kernel ℝ (sphere (0 : E) 1) where
  toFun r := vonMisesFisherNaturalMeasure ((r / σ ^ 2) • ν)
  measurable' := measurable_vonMisesFisherNaturalMeasure.comp (by fun_prop)

/-- The defining formula for `TauCeti.Probability.vmfDirectionKernel`. -/
theorem vmfDirectionKernel_apply (ν : E) (σ r : ℝ) :
    vmfDirectionKernel ν σ r = vonMisesFisherNaturalMeasure ((r / σ ^ 2) • ν) := by
  rfl

/-- Every row of `vmfDirectionKernel` has total mass at most one, including in dimension zero. -/
instance isFiniteKernel_vmfDirectionKernel (ν : E) (σ : ℝ) :
    IsFiniteKernel (vmfDirectionKernel ν σ) := by
  refine ⟨1, ENNReal.one_lt_top, fun r ↦ ?_⟩
  rw [vmfDirectionKernel_apply, vonMisesFisherNaturalMeasure_def]
  exact prob_le_one

/-- In positive dimension, `vmfDirectionKernel` is a Markov kernel. -/
instance isMarkovKernel_vmfDirectionKernel [Nontrivial E] (ν : E) (σ : ℝ) :
    IsMarkovKernel (vmfDirectionKernel ν σ) where
  isProbabilityMeasure _ := inferInstanceAs (IsProbabilityMeasure (vonMisesFisherNaturalMeasure _))

/-- In dimension zero the sphere is empty, so `vmfDirectionKernel` is the zero kernel. -/
@[simp]
theorem vmfDirectionKernel_of_subsingleton [Subsingleton E] (ν : E) (σ : ℝ) :
    vmfDirectionKernel ν σ = 0 := by
  ext r : 1
  simp [vmfDirectionKernel_apply]

/-- At zero mean vector, `vmfDirectionKernel` is the constant uniform sphere kernel. -/
@[simp]
theorem vmfDirectionKernel_zero_left (σ : ℝ) :
    vmfDirectionKernel (0 : E) σ = Kernel.const ℝ (uniformSphereMeasure E) := by
  ext r : 1
  simp [vmfDirectionKernel_apply]

/-- At zero noise scale, `vmfDirectionKernel` is the constant uniform sphere kernel under Lean's
division-by-zero convention. -/
@[simp]
theorem vmfDirectionKernel_zero_right (ν : E) :
    vmfDirectionKernel ν 0 = Kernel.const ℝ (uniformSphereMeasure E) := by
  ext r : 1
  simp [vmfDirectionKernel_apply]

/-- The direction kernel depends on `σ` only through `σ ^ 2`, so negating `σ` leaves it
unchanged. -/
@[simp]
theorem vmfDirectionKernel_neg_right (ν : E) (σ : ℝ) :
    vmfDirectionKernel ν (-σ) = vmfDirectionKernel ν σ := by
  ext r : 1
  simp [vmfDirectionKernel_apply]

/-- The direction kernel depends on `σ` only through `|σ|`. -/
@[simp]
theorem vmfDirectionKernel_abs_right (ν : E) (σ : ℝ) :
    vmfDirectionKernel ν |σ| = vmfDirectionKernel ν σ := by
  ext r : 1
  simp [vmfDirectionKernel_apply, sq_abs]

/-- At radius zero, `vmfDirectionKernel` returns the uniform sphere law. -/
@[simp]
theorem vmfDirectionKernel_apply_zero (ν : E) (σ : ℝ) :
    vmfDirectionKernel ν σ 0 = uniformSphereMeasure E := by
  simp [vmfDirectionKernel_apply]

/-- Absorbing the inverse variance `(σ ^ 2)⁻¹` into the mean vector reduces `vmfDirectionKernel`
to unit scale, including at `σ = 0`. -/
theorem vmfDirectionKernel_inv_sq_smul_one (ν : E) (σ : ℝ) :
    vmfDirectionKernel ((σ ^ 2)⁻¹ • ν) 1 = vmfDirectionKernel ν σ := by
  ext r : 1
  simp [vmfDirectionKernel_apply, smul_smul, div_eq_mul_inv]

/-- At nonnegative radius `r ≥ 0`, `vmfDirectionKernel ν σ r` is the direction/concentration von
Mises–Fisher law with mean direction `sphereDirection e ν` and concentration `r * ‖ν‖ / σ ^ 2`. -/
theorem vmfDirectionKernel_apply_of_nonneg (ν : E) (σ : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (e : sphere (0 : E) 1) :
    vmfDirectionKernel ν σ r = vonMisesFisherMeasure (sphereDirection e ν) (r * ‖ν‖ / σ ^ 2) := by
  have hκ : 0 ≤ r * ‖ν‖ / σ ^ 2 := by positivity
  rw [vmfDirectionKernel_apply, vonMisesFisherMeasure_of_nonneg _ hκ]
  congr 1
  rw [mul_div_right_comm, mul_smul, norm_smul_sphereDirection]

/-- Along a unit vector `m`, whenever `0 ≤ r * a`, `vmfDirectionKernel (a • m) σ r` is the
direction/concentration von Mises–Fisher law with mean direction `m` and concentration
`r * a / σ ^ 2`. -/
theorem vmfDirectionKernel_smul_apply_of_nonneg (m : sphere (0 : E) 1) {a r : ℝ}
    (har : 0 ≤ r * a) (σ : ℝ) :
    vmfDirectionKernel (a • (m : E)) σ r = vonMisesFisherMeasure m (r * a / σ ^ 2) := by
  have hκ : 0 ≤ r * a / σ ^ 2 := div_nonneg har (sq_nonneg σ)
  rw [vmfDirectionKernel_apply, vonMisesFisherMeasure_of_nonneg m hκ, smul_smul,
    mul_div_right_comm]

/-- For a unit mean vector `m` and nonnegative radius `r`, `vmfDirectionKernel` has mean direction
`m` and concentration `r / σ ^ 2`. -/
theorem vmfDirectionKernel_coe_apply_of_nonneg (m : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r)
    (σ : ℝ) :
    vmfDirectionKernel (m : E) σ r = vonMisesFisherMeasure m (r / σ ^ 2) := by
  simpa only [one_smul, mul_one] using
    vmfDirectionKernel_smul_apply_of_nonneg m (a := 1) (by simpa only [mul_one] using hr) σ

end Kernel

section TiltedRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar disintegration of an exponentially tilted radial law.** If `μ` has independent uniform
direction and radius, then tilting `μ` by `x ↦ ⟪θ, x⟫` gives a joint law of
`(‖x‖, sphereDirection e x)` equal to the tilted radius law composed with `vmfDirectionKernel θ 1`.
No integrability or finiteness hypothesis is needed: if `exp ⟪θ, ·⟫` is not `μ`-integrable, both
sides are the zero measure. -/
theorem map_norm_sphereDirection_tilted (μ : Measure E) (θ : E) (e : sphere (0 : E) 1)
    (hμ : μ.map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (μ.map fun x ↦ ‖x‖).prod (uniformSphereMeasure E)) :
    (μ.tilted fun x ↦ ⟪θ, x⟫).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      ((μ.tilted fun x ↦ ⟪θ, x⟫).map fun x ↦ ‖x‖) ⊗ₘ vmfDirectionKernel θ 1 := by
  let Φ : E → ℝ × sphere (0 : E) 1 := fun x ↦ (‖x‖, sphereDirection e x)
  have hΦ : Measurable Φ := measurable_norm.prodMk (measurable_sphereDirection e)
  let g : ℝ → sphere (0 : E) 1 → ℝ := fun r u ↦ ⟪r • θ, (u : E)⟫
  have hg : Measurable (Function.uncurry g) := by
    dsimp only [Function.uncurry, g]
    fun_prop
  have hcomp : (fun x : E ↦ ⟪θ, x⟫) = Function.uncurry g ∘ Φ := by
    funext x
    simp only [Function.comp_apply, Function.uncurry, g, Φ, real_inner_smul_left,
      ← real_inner_smul_right, norm_smul_sphereDirection]
  have hK : (⟨fun r ↦ (uniformSphereMeasure E).tilted (g r),
      Measure.measurable_tilted (uniformSphereMeasure E) hg⟩ : Kernel ℝ (sphere (0 : E) 1)) =
      vmfDirectionKernel θ 1 := by
    ext r : 1
    simp [vmfDirectionKernel_apply, vonMisesFisherNaturalMeasure_def, g]
  have hfst : ((μ.tilted fun x ↦ ⟪θ, x⟫).map Φ).fst = (μ.tilted fun x ↦ ⟪θ, x⟫).map (‖·‖) :=
    Measure.fst_map_prodMk measurable_norm (measurable_sphereDirection e)
  rw [← hfst, hcomp, Measure.map_tilted μ hΦ hg, hμ, ← hK]
  exact Measure.tilted_prod_eq_compProd (μ.map fun x ↦ ‖x‖) (uniformSphereMeasure E) hg

/-- **Polar disintegration for a tilted radial Lebesgue density.** No measurability
assumption on the profile is required. Isometry invariance gives the polar law and
negation invariance ensures finiteness whenever the exponential is integrable. -/
theorem map_norm_sphereDirection_withDensity_norm_tilted (e : sphere (0 : E) 1) {φ : ℝ → ℝ≥0∞}
    (θ : E) :
    (((volume : Measure E).withDensity fun x ↦ φ ‖x‖).tilted fun x ↦ ⟪θ, x⟫).map
        (fun x ↦ (‖x‖, sphereDirection e x)) =
      ((((volume : Measure E).withDensity fun x ↦ φ ‖x‖).tilted fun x ↦ ⟪θ, x⟫).map
        fun x ↦ ‖x‖) ⊗ₘ vmfDirectionKernel θ 1 := by
  set μ := (volume : Measure E).withDensity fun x ↦ φ ‖x‖
  by_cases hint : Integrable (fun x ↦ exp ⟪θ, x⟫) μ
  · have hneg : μ.map (-·) = μ :=
      map_linearIsometryEquiv_withDensity_norm (LinearIsometryEquiv.neg ℝ) φ
    have : IsFiniteMeasure μ := Measure.isFiniteMeasure_of_integrable_exp_of_map_eq_self
      hneg (.of_forall fun x ↦ inner_neg_right θ x) hint
    exact map_norm_sphereDirection_tilted μ θ e (map_norm_sphereDirection_withDensity_norm e)
  · simp [tilted_of_not_integrable hint]

end TiltedRadial

section GaussianOrigin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian origin of the von Mises–Fisher distribution.** For `X = ν + σ Z` with `Z` standard
Gaussian on `E` and `σ ≠ 0`, the joint law of `(‖X‖, sphereDirection e X)` is the law of `‖X‖`
composed with `vmfDirectionKernel ν σ`. Holds in every positive dimension (including `d = 1`) and
for every nonzero real `σ`. -/
theorem map_norm_sphereDirection_gaussian (ν : E) {σ : ℝ} (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    ((stdGaussian E).map fun z ↦ ν + σ • z).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (((stdGaussian E).map fun z ↦ ν + σ • z).map fun x ↦ ‖x‖) ⊗ₘ vmfDirectionKernel ν σ := by
  rw [map_add_smul_stdGaussian_eq_tilted ν hσ, ← vmfDirectionKernel_inv_sq_smul_one ν σ]
  refine map_norm_sphereDirection_tilted ((stdGaussian E).map (σ • ·)) ((σ ^ 2)⁻¹ • ν) e ?_
  rw [map_norm_sphereDirection_smul_stdGaussian hσ e, map_norm_smul_stdGaussian hσ]

/-- **Radial marginal of an isotropic Gaussian.** In positive dimension, for `σ ≠ 0`, the law of
`‖ν + σ Z‖` is the chi law of scale `|σ|` weighted by
`r ↦ exp (-‖ν‖ ^ 2 / (2 * σ ^ 2)) * ∫ u, exp ⟪(r / σ ^ 2) • ν, u⟫ ∂uniformSphereMeasure E`,
where the integral is over the uniform law on the unit sphere. -/
theorem map_norm_gaussian_eq_withDensity_chiMeasure [Nontrivial E] (ν : E) {σ : ℝ} (hσ : σ ≠ 0) :
    ((stdGaussian E).map fun z ↦ ν + σ • z).map (fun x ↦ ‖x‖) =
      (chiMeasure (Module.finrank ℝ E) |σ|).withDensity fun r ↦
        ENNReal.ofReal (exp (-‖ν‖ ^ 2 / (2 * σ ^ 2)) *
          ∫ u : sphere (0 : E) 1, exp ⟪(r / σ ^ 2) • ν, (u : E)⟫ ∂uniformSphereMeasure E) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let Φ : E → ℝ × sphere (0 : E) 1 := fun x ↦ (‖x‖, sphereDirection e x)
  have hΦ : Measurable Φ := measurable_norm.prodMk (measurable_sphereDirection e)
  let F : ℝ × sphere (0 : E) 1 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (exp (⟪(p.fst / σ ^ 2) • ν, (p.snd : E)⟫ - ‖ν‖ ^ 2 / (2 * σ ^ 2)))
  have hFcomp : (fun x : E ↦ ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2)))) =
      F ∘ Φ := by
    funext x
    simp only [Function.comp_apply, F, Φ]
    congr 3
    rw [real_inner_smul_left, div_mul_eq_mul_div, ← real_inner_smul_right,
      norm_smul_sphereDirection]
  have hfst : (((stdGaussian E).map fun z ↦ ν + σ • z).map Φ).fst =
      ((stdGaussian E).map fun z ↦ ν + σ • z).map (fun x ↦ ‖x‖) :=
    Measure.fst_map_prodMk measurable_norm (measurable_sphereDirection e)
  rw [← hfst, map_add_smul_stdGaussian_eq_withDensity ν hσ, hFcomp,
    Measure.map_withDensity_comp hΦ.aemeasurable (by fun_prop),
    map_norm_sphereDirection_smul_stdGaussian hσ e, Measure.fst_withDensity_prod (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only [F]
  have hint := (integrable_exp_inner_uniformSphereMeasure ((r / σ ^ 2) • ν)).const_mul
    (exp (-‖ν‖ ^ 2 / (2 * σ ^ 2)))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ by positivity)]
  refine lintegral_congr fun u ↦ congrArg ENNReal.ofReal ?_
  rw [← exp_add]
  congr 1
  ring

/-- **Directional (projected normal) marginal as a von Mises–Fisher mixture.** For `X = ν + σ Z`
with `σ ≠ 0`, the law of `sphereDirection e X` is the composition of `vmfDirectionKernel ν σ` with
the law of `‖X‖`. -/
theorem map_sphereDirection_gaussian_eq_comp (ν : E) {σ : ℝ} (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    ((stdGaussian E).map fun z ↦ ν + σ • z).map (sphereDirection e) =
      vmfDirectionKernel ν σ ∘ₘ (((stdGaussian E).map fun z ↦ ν + σ • z).map fun x ↦ ‖x‖) := by
  have hsnd : (((stdGaussian E).map fun z ↦ ν + σ • z).map
      fun x ↦ (‖x‖, sphereDirection e x)).snd =
      ((stdGaussian E).map fun z ↦ ν + σ • z).map (sphereDirection e) :=
    Measure.snd_map_prodMk measurable_norm (measurable_sphereDirection e)
  rw [← hsnd, map_norm_sphereDirection_gaussian ν hσ e, Measure.snd_compProd]

/-- **Conditional law of direction given radius for an isotropic Gaussian.** For `X = ν + σ Z`
with `σ ≠ 0`, the regular conditional distribution of `sphereDirection e X` given `‖X‖` agrees
almost everywhere with `vmfDirectionKernel ν σ`. -/
theorem condDistrib_sphereDirection_norm_gaussian [Nonempty (sphere (0 : E) 1)] (ν : E) {σ : ℝ}
    (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    condDistrib (sphereDirection e) (fun x : E ↦ ‖x‖)
        ((stdGaussian E).map fun z ↦ ν + σ • z) =ᵐ[
      ((stdGaussian E).map fun z ↦ ν + σ • z).map fun x ↦ ‖x‖]
      vmfDirectionKernel ν σ := by
  have : IsProbabilityMeasure ((stdGaussian E).map fun z ↦ ν + σ • z) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_norm
    (measurable_sphereDirection e) (map_norm_sphereDirection_gaussian ν hσ e)

/-- **Direction/concentration conditional law for an isotropic Gaussian.** Almost surely under the
radius `r = ‖ν + σ Z‖`, the conditional law of `sphereDirection e X` given `‖X‖ = r` is
`vonMisesFisherMeasure (sphereDirection e ν) (r * ‖ν‖ / σ ^ 2)`. -/
theorem condDistrib_sphereDirection_norm_gaussian_ae_eq_vonMisesFisherMeasure
    [Nonempty (sphere (0 : E) 1)] (ν : E) {σ : ℝ} (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    ∀ᵐ r ∂(((stdGaussian E).map fun z ↦ ν + σ • z).map fun x ↦ ‖x‖),
      condDistrib (sphereDirection e) (fun x : E ↦ ‖x‖)
          ((stdGaussian E).map fun z ↦ ν + σ • z) r =
        vonMisesFisherMeasure (sphereDirection e ν) (r * ‖ν‖ / σ ^ 2) := by
  have hnonneg : ∀ᵐ r ∂(((stdGaussian E).map fun z ↦ ν + σ • z).map fun x ↦ ‖x‖), 0 ≤ r := by
    rw [ae_map_iff measurable_norm.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun x ↦ norm_nonneg x
  filter_upwards [condDistrib_sphereDirection_norm_gaussian ν hσ e, hnonneg] with r hr h0
  rw [hr, vmfDirectionKernel_apply_of_nonneg ν σ h0 e]

section MultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Isotropic multivariate Gaussian origin (`σ ^ 2 • 1`).** For `σ ≠ 0`, the joint law of
`(‖X‖, sphereDirection e X)` under `multivariateGaussian ν (σ ^ 2 • 1)` is the law of `‖X‖`
composed with `vmfDirectionKernel ν σ`. -/
theorem map_norm_sphereDirection_multivariateGaussian_sq_smul_one (ν : EuclideanSpace ℝ ι) {σ : ℝ}
    (hσ : σ ≠ 0) (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (multivariateGaussian ν (σ ^ 2 • (1 : Matrix ι ι ℝ))).map
        (fun x ↦ (‖x‖, sphereDirection e x)) =
      ((multivariateGaussian ν (σ ^ 2 • (1 : Matrix ι ι ℝ))).map fun x ↦ ‖x‖) ⊗ₘ
        vmfDirectionKernel ν σ := by
  rw [EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]
  exact map_norm_sphereDirection_gaussian ν hσ e

/-- **Isotropic multivariate Gaussian origin (`v • 1`).** For `v > 0`, the joint law of
`(‖X‖, sphereDirection e X)` under `multivariateGaussian ν (v • 1)` is the law of `‖X‖` composed
with `vmfDirectionKernel ν √v` (sending `r` to natural parameter `(r / v) • ν`). -/
theorem map_norm_sphereDirection_multivariateGaussian_smul_one (ν : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (multivariateGaussian ν (v • (1 : Matrix ι ι ℝ))).map
        (fun x ↦ (‖x‖, sphereDirection e x)) =
      ((multivariateGaussian ν (v • (1 : Matrix ι ι ℝ))).map fun x ↦ ‖x‖) ⊗ₘ
        vmfDirectionKernel ν √v := by
  have h := map_norm_sphereDirection_multivariateGaussian_sq_smul_one ν (sqrt_pos.2 hv).ne' e
  rwa [sq_sqrt hv.le] at h

end MultivariateGaussian

end GaussianOrigin

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

section HasLaw

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}

/-- If `X` has the law of `ν + σ Z` with `σ ≠ 0`, then the joint law of `(‖X‖, sphereDirection e X)`
is the law of `‖X‖` composed with `vmfDirectionKernel ν σ`. -/
theorem HasLaw.map_norm_sphereDirection_gaussian {X : Ω → E} {ν : E} {σ : ℝ} (hσ : σ ≠ 0)
    (hX : HasLaw X ((stdGaussian E).map fun z ↦ ν + σ • z) P) (e : sphere (0 : E) 1) :
    P.map (fun ω ↦ (‖X ω‖, sphereDirection e (X ω))) =
      (P.map fun ω ↦ ‖X ω‖) ⊗ₘ vmfDirectionKernel ν σ := by
  have h1 : P.map (fun ω ↦ (‖X ω‖, sphereDirection e (X ω))) =
      (P.map X).map (fun x ↦ (‖x‖, sphereDirection e x)) :=
    (AEMeasurable.map_map_of_aemeasurable
      (measurable_norm.prodMk (measurable_sphereDirection e)).aemeasurable hX.aemeasurable).symm
  have h2 : P.map (fun ω ↦ ‖X ω‖) = (P.map X).map (fun x ↦ ‖x‖) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_norm.aemeasurable hX.aemeasurable).symm
  rw [h1, h2, hX.map_eq]
  exact TauCeti.Probability.map_norm_sphereDirection_gaussian ν hσ e

/-- If `X` has the law of `ν + σ Z` with `σ ≠ 0`, then the regular conditional distribution of
`sphereDirection e X` given `‖X‖` agrees almost everywhere with `vmfDirectionKernel ν σ`. -/
theorem HasLaw.condDistrib_sphereDirection_norm_gaussian [Nonempty (sphere (0 : E) 1)]
    [IsFiniteMeasure P] {X : Ω → E} {ν : E} {σ : ℝ} (hσ : σ ≠ 0)
    (hX : HasLaw X ((stdGaussian E).map fun z ↦ ν + σ • z) P) (e : sphere (0 : E) 1) :
    condDistrib (fun ω ↦ sphereDirection e (X ω)) (fun ω ↦ ‖X ω‖) P =ᵐ[P.map fun ω ↦ ‖X ω‖]
      vmfDirectionKernel ν σ := by
  exact condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_norm.comp_aemeasurable hX.aemeasurable)
    ((measurable_sphereDirection e).comp_aemeasurable hX.aemeasurable)
    (hX.map_norm_sphereDirection_gaussian hσ e)

/-- If `Z` is a standard Gaussian random vector and `σ ≠ 0`, then the regular conditional
distribution of `sphereDirection e (ν + σ • Z)` given `‖ν + σ • Z‖` agrees almost everywhere with
`vmfDirectionKernel ν σ`. -/
theorem HasLaw.condDistrib_sphereDirection_norm_add_smul_stdGaussian [Nonempty (sphere (0 : E) 1)]
    [IsFiniteMeasure P] {Z : Ω → E} (hZ : HasLaw Z (stdGaussian E) P) (ν : E) {σ : ℝ} (hσ : σ ≠ 0)
    (e : sphere (0 : E) 1) :
    condDistrib (fun ω ↦ sphereDirection e (ν + σ • Z ω)) (fun ω ↦ ‖ν + σ • Z ω‖) P =ᵐ[
      P.map fun ω ↦ ‖ν + σ • Z ω‖]
      vmfDirectionKernel ν σ := by
  have hX : HasLaw (fun ω ↦ ν + σ • Z ω) ((stdGaussian E).map fun z ↦ ν + σ • z) P :=
    (HasLaw.mk (X := fun z : E ↦ ν + σ • z) (by fun_prop) rfl).fun_comp hZ
  exact hX.condDistrib_sphereDirection_norm_gaussian hσ e

end HasLaw

section MultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `X` has law `multivariateGaussian ν (v • 1)` with `v > 0`, the conditional
distribution of `sphereDirection e X` given `‖X‖` agrees almost everywhere with
`vmfDirectionKernel ν √v`, whose natural parameter at radius `r` is `(r / v) • ν`. -/
theorem HasLaw.condDistrib_sphereDirection_norm_multivariateGaussian_smul_one
    [Nonempty (sphere (0 : EuclideanSpace ℝ ι) 1)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} {ν : EuclideanSpace ℝ ι} {v : ℝ}
    (hX : HasLaw X (multivariateGaussian ν (v • (1 : Matrix ι ι ℝ))) P)
    (hv : 0 < v) (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    condDistrib (fun ω ↦ sphereDirection e (X ω)) (fun ω ↦ ‖X ω‖) P =ᵐ[P.map fun ω ↦ ‖X ω‖]
      vmfDirectionKernel ν √v := by
  have hX' : HasLaw X ((stdGaussian (EuclideanSpace ℝ ι)).map fun z ↦ ν + √v • z) P := by
    rw [← EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian, sq_sqrt hv.le]
    exact hX
  exact hX'.condDistrib_sphereDirection_norm_gaussian (sqrt_pos.mpr hv).ne' e

end MultivariateGaussian

end ProbabilityTheory

namespace TauCeti.Probability

section Checks

/-- Check at `ν = 0`, `σ = 1`: `vmfDirectionKernel` is constantly `uniformSphereMeasure E`, and
`map_norm_sphereDirection_gaussian` recovers the product of the chi and uniform sphere laws. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : sphere (0 : E) 1) :
    ((stdGaussian E).map fun z ↦ (0 : E) + (1 : ℝ) • z).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (chiMeasure (Module.finrank ℝ E) 1).prod (uniformSphereMeasure E) := by
  rw [map_norm_sphereDirection_gaussian 0 one_ne_zero e, vmfDirectionKernel_zero_left,
    Measure.compProd_const]
  simp [stdGaussian_map_norm]

/-- Check (Hornik–Grün, Section 1): for unit mean `m`, covariance `κ⁻¹ • 1` (`κ > 0`), and
radius `1`, the conditional direction law is `vonMisesFisherMeasure m κ`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 < κ) :
    vmfDirectionKernel (m : E) √(κ⁻¹) 1 = vonMisesFisherMeasure m κ := by
  rw [vmfDirectionKernel_coe_apply_of_nonneg m zero_le_one, sq_sqrt (inv_nonneg.2 hκ.le),
    div_inv_eq_mul, one_mul]

/-- Planar numerical check: for `ν = 1.7 (0.8, -0.6)` and `σ = 0.9` in `ℝ²`, at radii
`r ∈ {0.3, 1, 2.5}` the kernel returns the von Mises–Fisher law with direction `(0.8, -0.6)` and
exact concentrations `17 / 27`, `170 / 81`, `425 / 81`. -/
example :
    let m : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![4 / 5, -3 / 5], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        norm_num [Fin.sum_univ_two]⟩
    let ν : EuclideanSpace ℝ (Fin 2) := (17 / 10 : ℝ) • (m : EuclideanSpace ℝ (Fin 2))
    vmfDirectionKernel ν (9 / 10) (3 / 10) = vonMisesFisherMeasure m (17 / 27) ∧
      vmfDirectionKernel ν (9 / 10) 1 = vonMisesFisherMeasure m (170 / 81) ∧
      vmfDirectionKernel ν (9 / 10) (5 / 2) = vonMisesFisherMeasure m (425 / 81) := by
  intro m ν
  refine ⟨?_, ?_, ?_⟩
  · rw [vmfDirectionKernel_smul_apply_of_nonneg m (by norm_num)]
    norm_num
  · rw [vmfDirectionKernel_smul_apply_of_nonneg m (by norm_num)]
    norm_num
  · rw [vmfDirectionKernel_smul_apply_of_nonneg m (by norm_num)]
    norm_num

/-- Sharpness of `σ ≠ 0` in `map_norm_sphereDirection_gaussian`: at `σ = 0` on `ℝ`, `X = 0`
assigns mass `1` to `{(0, e)}`, whereas `(δ_0 ⊗ₘ vmfDirectionKernel 0 0) {(0, e)} = 1 / 2`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    ((stdGaussian ℝ).map fun z : ℝ ↦ (0 : ℝ) + (0 : ℝ) • z).map
        (fun x ↦ (‖x‖, sphereDirection e x)) ≠
      (((stdGaussian ℝ).map fun z : ℝ ↦ (0 : ℝ) + (0 : ℝ) • z).map fun x ↦ ‖x‖) ⊗ₘ
        vmfDirectionKernel (0 : ℝ) 0 := by
  intro e h
  have h0 : (stdGaussian ℝ).map (fun _ : ℝ ↦ (0 : ℝ)) = Measure.dirac (0 : ℝ) := by
    rw [Measure.map_const, measure_univ, one_smul]
  simp only [zero_smul, add_zero, h0, Measure.map_dirac, norm_zero, sphereDirection_zero,
    vmfDirectionKernel_zero_right, Measure.compProd_const] at h
  have hev := congrArg (fun μ : Measure (ℝ × sphere (0 : ℝ) 1) ↦ μ ({0} ×ˢ {e})) h
  simp only [Measure.dirac_apply' _ ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    mem_prod, mem_singleton_iff, and_self, indicator_of_mem, Pi.one_apply, Measure.prod_prod,
    uniformSphereMeasure_singleton_of_finrank_eq_one (Module.finrank_self ℝ) e] at hev
  have hreal := congrArg ENNReal.toReal hev
  norm_num at hreal

/-- Sharpness of `0 ≤ r` in `vmfDirectionKernel_apply_of_nonneg`: at `r = -1`, `ν = 1`, `σ = 1`
on `ℝ`, `vmfDirectionKernel 1 1 (-1)` is a probability measure whereas
`vonMisesFisherMeasure e (-1) = 0`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    vmfDirectionKernel (1 : ℝ) 1 (-1) ≠ vonMisesFisherMeasure e ((-1) * ‖(1 : ℝ)‖ / 1 ^ 2) := by
  intro e h
  have hev := congrArg (fun μ : Measure (sphere (0 : ℝ) 1) ↦ μ univ) h
  rw [vmfDirectionKernel_apply, measure_univ, norm_one, one_pow, div_one, mul_one,
    vonMisesFisherMeasure_of_neg e (by norm_num)] at hev
  simp at hev

/-- Sharpness of `[Nontrivial E]` in `map_norm_gaussian_eq_withDensity_chiMeasure`: on
`EuclideanSpace ℝ (Fin 0)`, the sphere is empty so the integral vanishes while the norm law is
`Measure.dirac 0`. -/
example :
    ((stdGaussian (EuclideanSpace ℝ (Fin 0))).map fun z ↦ (0 : EuclideanSpace ℝ (Fin 0)) +
        (1 : ℝ) • z).map (fun x ↦ ‖x‖) ≠
      (chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))) |1|).withDensity fun r ↦
        ENNReal.ofReal (exp (-‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ 2 / (2 * 1 ^ 2)) *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
            exp ⟪(r / 1 ^ 2) • (0 : EuclideanSpace ℝ (Fin 0)), (u : EuclideanSpace ℝ (Fin 0))⟫
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 0))) := by
  intro h
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using x.property⟩
  have hev := congrArg (fun μ : Measure ℝ ↦ μ univ) h
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin 0))).map fun z ↦
      (0 : EuclideanSpace ℝ (Fin 0)) + (1 : ℝ) • z) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure (((stdGaussian (EuclideanSpace ℝ (Fin 0))).map fun z ↦
      (0 : EuclideanSpace ℝ (Fin 0)) + (1 : ℝ) • z).map fun x ↦ ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff measurable_norm.aemeasurable).2 inferInstance
  simp [integral_of_isEmpty] at hev

/-- Sharpness of the radial-factorization hypothesis in `map_norm_sphereDirection_tilted`: for the
non-radial law `μ = Measure.dirac 1` on `ℝ` and `θ = 0`, the joint law is `Measure.dirac (1, e)`
rather than `(Measure.dirac 1) ⊗ₘ vmfDirectionKernel 0 1`. -/
example :
    let e : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let μ : Measure ℝ := Measure.dirac 1
    (μ.tilted fun x ↦ ⟪(0 : ℝ), x⟫).map (fun x ↦ (‖x‖, sphereDirection e x)) ≠
      ((μ.tilted fun x ↦ ⟪(0 : ℝ), x⟫).map fun x ↦ ‖x‖) ⊗ₘ vmfDirectionKernel (0 : ℝ) 1 := by
  intro e μ h
  have htilt : μ.tilted (fun x : ℝ ↦ ⟪(0 : ℝ), x⟫) = Measure.dirac 1 := by
    simp [μ]
  have he : (e : ℝ) = 1 := rfl
  have he' := (congrArg (sphereDirection e) he.symm).trans (sphereDirection_coe e e)
  rw [htilt, Measure.map_dirac, Measure.map_dirac, norm_one, he',
    vmfDirectionKernel_zero_left, Measure.compProd_const] at h
  have hev := congrArg (fun ν : Measure (ℝ × sphere (0 : ℝ) 1) ↦ ν ({1} ×ˢ {e})) h
  simp only [Measure.dirac_apply' _ ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    mem_prod, mem_singleton_iff, and_self, indicator_of_mem, Pi.one_apply, Measure.prod_prod,
    uniformSphereMeasure_singleton_of_finrank_eq_one (Module.finrank_self ℝ) e] at hev
  have hreal := congrArg ENNReal.toReal hev
  norm_num at hreal

end Checks

end TauCeti.Probability
