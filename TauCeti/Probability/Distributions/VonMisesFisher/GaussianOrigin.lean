/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic

import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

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
  `TauCeti.Probability.condDistrib_sphereDirection_norm_multivariateGaussian_smul_one`:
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
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [vmfDirectionKernel_apply]
  · rw [vmfDirectionKernel_apply, measure_univ]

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
theorem vmfDirectionKernel_neg (ν : E) (σ : ℝ) :
    vmfDirectionKernel ν (-σ) = vmfDirectionKernel ν σ := by
  ext r : 1
  simp [vmfDirectionKernel_apply]

/-- The direction kernel depends on `σ` only through `|σ|`. -/
@[simp]
theorem vmfDirectionKernel_abs (ν : E) (σ : ℝ) :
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

private lemma isFiniteKernel_tilted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) :
    IsFiniteKernel (⟨fun a ↦ ν.tilted (g a), Measure.measurable_tilted ν hg⟩ : Kernel α β) := by
  refine ⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩
  change ν.tilted (g a) univ ≤ 1
  rcases eq_zero_or_neZero ν with rfl | _
  · simp
  by_cases hint : Integrable (fun b ↦ exp (g a b)) ν
  · have := isProbabilityMeasure_tilted hint
    simp
  · simp [tilted_of_not_integrable hint]

/-- The first marginal of an exponentially tilted product measure has density proportional to the
fibre exponential moments. -/
private lemma fst_tilted_prod_of_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) (ν : Measure β) [SFinite ν] [NeZero (ρ.prod ν)] {g : α → β → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hint : Integrable (fun p : α × β ↦ exp (g p.fst p.snd)) (ρ.prod ν)) :
    ((ρ.prod ν).tilted (Function.uncurry g)).fst =
      ρ.withDensity fun a ↦
        ENNReal.ofReal (∫ p, exp (Function.uncurry g p) ∂ρ.prod ν)⁻¹ *
          ∫⁻ b, ENNReal.ofReal (exp (g a b)) ∂ν := by
  have hC : 0 < ∫ p : α × β, exp (Function.uncurry g p) ∂ρ.prod ν := integral_exp_pos hint
  rw [Measure.tilted, Measure.fst_withDensity_prod (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun a ↦ ?_)
  have hmul (b : β) : ENNReal.ofReal (exp (Function.uncurry g (a, b)) /
      ∫ x, exp (Function.uncurry g x) ∂ρ.prod ν) =
      ENNReal.ofReal (∫ x, exp (Function.uncurry g x) ∂ρ.prod ν)⁻¹ *
        ENNReal.ofReal (exp (g a b)) := by
    rw [Function.uncurry, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hC.le)]
  simp_rw [hmul]
  exact lintegral_const_mul _ (by fun_prop)

/-- Core set-evaluation step for disintegrating an exponentially tilted product measure when the
joint exponential weight is integrable and the product measure is nonzero. -/
private lemma tilted_prod_eq_compProd_of_integrable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ρ : Measure α) (ν : Measure β) [SFinite ν] [NeZero (ρ.prod ν)]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g))
    (hint : Integrable (fun p : α × β ↦ exp (g p.fst p.snd)) (ρ.prod ν)) :
    (ρ.prod ν).tilted (Function.uncurry g) =
      ((ρ.prod ν).tilted (Function.uncurry g)).fst ⊗ₘ
        ⟨fun a ↦ ν.tilted (g a), Measure.measurable_tilted ν hg⟩ := by
  have : NeZero ν := ⟨fun h ↦ NeZero.ne (ρ.prod ν) (by simp [h])⟩
  have : IsProbabilityMeasure ((ρ.prod ν).tilted (Function.uncurry g)) :=
    isProbabilityMeasure_tilted hint
  have : IsFiniteKernel (⟨fun a ↦ ν.tilted (g a), Measure.measurable_tilted ν hg⟩ :
      Kernel α β) := isFiniteKernel_tilted ν hg
  set C : ℝ := ∫ p : α × β, exp (Function.uncurry g p) ∂ρ.prod ν with hC_def
  have hC : 0 < C := integral_exp_pos hint
  set Z : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, ENNReal.ofReal (exp (g a b)) ∂ν
  have hZ_meas : Measurable Z := (hg.exp.ennreal_ofReal).lintegral_prod_right'
  have hZ_lt : ∀ᵐ a ∂ρ, Z a < ∞ := by
    refine ae_lt_top hZ_meas ?_
    rw [← lintegral_prod (fun p : α × β ↦ ENNReal.ofReal (exp (g p.fst p.snd))) (by fun_prop)]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)).1
      hint.hasFiniteIntegral).ne
  ext s hs
  rw [Measure.compProd_apply hs, fst_tilted_prod_of_integrable ρ ν hg hint,
    lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop : Measurable fun a ↦ ENNReal.ofReal C⁻¹ * Z a)
      (Kernel.measurable_kernel_prodMk_left hs),
    Measure.tilted, Measure.withDensity_prod_apply (by fun_prop) hs]
  refine lintegral_congr_ae (hZ_lt.mono fun a ha ↦ ?_)
  have hint_a : Integrable (fun b ↦ exp (g a b)) ν :=
    ⟨(hg.comp measurable_prodMk_left).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)).2 ha⟩
  have hZa0 : Z a ≠ 0 := by
    dsimp only [Z]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_a (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    exact (ENNReal.ofReal_pos.2 (integral_exp_pos hint_a)).ne'
  have hmul (b : β) : ENNReal.ofReal (exp (Function.uncurry g (a, b)) /
      ∫ x, exp (Function.uncurry g x) ∂ρ.prod ν) =
      ENNReal.ofReal C⁻¹ * ENNReal.ofReal (exp (g a b)) := by
    rw [← hC_def, Function.uncurry, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hC.le)]
  simp_rw [hmul]
  rw [lintegral_const_mul _ (by fun_prop)]
  simp only [Kernel.coe_mk, Pi.mul_apply, TauCeti.tilted_apply_eq_div hint_a, mul_assoc]
  exact congrArg (ENNReal.ofReal C⁻¹ * ·) (ENNReal.mul_div_cancel hZa0 ha.ne).symm

/-- Disintegration of an exponentially tilted product measure: for any measures `ρ` and `ν` and
jointly measurable potential `g`, tilting `ρ.prod ν` by `g` yields its first marginal composed
with the kernel `a ↦ ν.tilted (g a)`. -/
private lemma tilted_prod_eq_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) (ν : Measure β) {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) :
    (ρ.prod ν).tilted (Function.uncurry g) =
      ((ρ.prod ν).tilted (Function.uncurry g)).fst ⊗ₘ
        ⟨fun a ↦ ν.tilted (g a), Measure.measurable_tilted ν hg⟩ := by
  by_cases hν : SFinite ν
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hν]
  rcases eq_zero_or_neZero (ρ.prod ν) with h0 | _
  · simp [h0]
  by_cases hint : Integrable (fun p : α × β ↦ exp (g p.fst p.snd)) (ρ.prod ν)
  · exact tilted_prod_eq_compProd_of_integrable ρ ν hg hint
  · have hzero : (ρ.prod ν).tilted (Function.uncurry g) = 0 := tilted_of_not_integrable hint
    simp [hzero]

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
    change Measurable fun p : ℝ × sphere (0 : E) 1 ↦ ⟪p.fst • θ, (p.snd : E)⟫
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
  have hfst : ((μ.tilted fun x ↦ ⟪θ, x⟫).map Φ).fst = (μ.tilted fun x ↦ ⟪θ, x⟫).map (‖·‖) := by
    rw [Measure.fst, Measure.map_map measurable_fst hΦ]
    rfl
  rw [← hfst, hcomp, Measure.map_tilted μ hΦ hg, hμ, ← hK]
  exact tilted_prod_eq_compProd (μ.map fun x ↦ ‖x‖) (uniformSphereMeasure E) hg

/-- A radial Lebesgue density is invariant under negation `x ↦ -x`. -/
private lemma map_neg_withDensity_norm {φ : ℝ → ℝ≥0∞} :
    ((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map (-·) =
      (volume : Measure E).withDensity fun x ↦ φ ‖x‖ := by
  have hvol : (volume : Measure E).map (MeasurableEquiv.neg E) = volume :=
    (LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq
  have h := (MeasurableEquiv.neg E).map_withDensity (volume : Measure E) fun x ↦ φ ‖x‖
  rw [hvol] at h
  exact h.trans (withDensity_congr_ae (ae_of_all _ fun x ↦ by simp))

/-- If a linear exponential weight `exp ⟪θ, ·⟫` is integrable for a radial Lebesgue density, then
that radial measure is finite (by negation symmetry and `2 ≤ exp t + exp (-t)`). -/
private lemma isFiniteMeasure_of_integrable_exp_inner_withDensity_norm {φ : ℝ → ℝ≥0∞} {θ : E}
    (hint : Integrable (fun x ↦ exp ⟪θ, x⟫) ((volume : Measure E).withDensity fun x ↦ φ ‖x‖)) :
    IsFiniteMeasure ((volume : Measure E).withDensity fun x ↦ φ ‖x‖) := by
  set μ := (volume : Measure E).withDensity fun x ↦ φ ‖x‖
  have hmap : Integrable (fun x ↦ exp ⟪θ, x⟫) (μ.map (-·)) :=
    (map_neg_withDensity_norm (E := E) (φ := φ)).symm ▸ hint
  have hneg : Integrable (fun x ↦ exp (-⟪θ, x⟫)) μ := by
    have h := (integrable_map_measure hmap.aestronglyMeasurable measurable_neg.aemeasurable).1 hmap
    simpa only [Function.comp_def, inner_neg_right] using h
  have h2 : Integrable (fun _ : E ↦ (2 : ℝ)) μ :=
    (hint.add hneg).mono' aestronglyMeasurable_const (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by norm_num), Pi.add_apply]
      linarith [add_one_le_exp ⟪θ, x⟫, add_one_le_exp (-⟪θ, x⟫)])
  exact (integrable_const_iff.1 h2).resolve_left (by norm_num)

/-- **Polar disintegration for a tilted radial Lebesgue density.** Tilting any radial measure
`(volume : Measure E).withDensity (fun x ↦ φ ‖x‖)` (`hφ : Measurable φ`) by `x ↦ ⟪θ, x⟫` yields
the radial marginal composed with `vmfDirectionKernel θ 1`. No finiteness hypothesis is needed: if
the radial measure is infinite, `exp ⟪θ, ·⟫` is not integrable and both sides are zero. -/
theorem map_norm_sphereDirection_withDensity_norm_tilted (e : sphere (0 : E) 1) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (θ : E) :
    (((volume : Measure E).withDensity fun x ↦ φ ‖x‖).tilted fun x ↦ ⟪θ, x⟫).map
        (fun x ↦ (‖x‖, sphereDirection e x)) =
      ((((volume : Measure E).withDensity fun x ↦ φ ‖x‖).tilted fun x ↦ ⟪θ, x⟫).map
        fun x ↦ ‖x‖) ⊗ₘ vmfDirectionKernel θ 1 := by
  set μ := (volume : Measure E).withDensity fun x ↦ φ ‖x‖
  by_cases hint : Integrable (fun x ↦ exp ⟪θ, x⟫) μ
  · have : IsFiniteMeasure μ := isFiniteMeasure_of_integrable_exp_inner_withDensity_norm hint
    refine map_norm_sphereDirection_tilted μ θ e ?_
    have hswap := congrArg (Measure.map Prod.swap) (map_sphereDirection_prod_norm_withDensity e hφ)
    rw [Measure.map_map measurable_swap ((measurable_sphereDirection e).prodMk measurable_norm),
      Measure.prod_swap] at hswap
    exact hswap
  · simp [tilted_of_not_integrable hint]

end TiltedRadial

section GaussianOrigin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Negating the noise scale does not change the centered isotropic Gaussian law `(stdGaussian E)
.map (σ • ·)`. -/
private lemma map_abs_smul_stdGaussian (σ : ℝ) :
    (stdGaussian E).map (σ • ·) = (stdGaussian E).map (|σ| • ·) := by
  rcases abs_choice σ with h | h
  · rw [h]
  · rw [h]
    conv_lhs => rw [← stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E)),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp

/-- **Scaled Cameron–Martin formula.** For `σ ≠ 0`, the law of `ν + σ Z` has density
`exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2))` relative to the law of `σ Z`. -/
theorem map_add_smul_stdGaussian_eq_withDensity (ν : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussian E).map (fun z ↦ ν + σ • z) =
      ((stdGaussian E).map (σ • ·)).withDensity fun x ↦
        ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2))) := by
  let δ : E := σ⁻¹ • ν
  let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2)))
  have hcomp : (fun z : E ↦ ν + σ • z) = (σ • ·) ∘ (· + δ) := by
    funext z
    simp only [Function.comp_apply, δ, smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_comm]
  have hfcomp : (fun z : E ↦ ENNReal.ofReal (exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2))) = f ∘ (σ • ·) := by
    funext z
    simp only [Function.comp_apply, f, δ, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_inv, mul_pow, inv_pow, sq_abs, real_inner_comm z ν]
    congr 2
    field_simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_right_stdGaussian_eq_withDensity δ, hfcomp]
  exact Measure.map_withDensity_comp (by fun_prop) (by fun_prop)

/-- **Shifted isotropic Gaussian as an exponential tilt.** For `σ ≠ 0`, the law of `ν + σ Z` is
the law of `σ Z` tilted by `x ↦ ⟪(σ ^ 2)⁻¹ • ν, x⟫`. -/
theorem map_add_smul_stdGaussian_eq_tilted (ν : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussian E).map (fun z ↦ ν + σ • z) =
      ((stdGaussian E).map (σ • ·)).tilted fun x ↦ ⟪(σ ^ 2)⁻¹ • ν, x⟫ := by
  have hwd := map_add_smul_stdGaussian_eq_withDensity ν hσ
  have heq : (fun x : E ↦ ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2)))) =
      fun x : E ↦ ENNReal.ofReal (exp (-(‖ν‖ ^ 2 / (2 * σ ^ 2))) *
        exp ⟪(σ ^ 2)⁻¹ • ν, x⟫) := by
    funext x
    rw [← exp_add, real_inner_smul_left]
    congr 2
    ring
  rw [heq] at hwd
  have : IsProbabilityMeasure (((stdGaussian E).map (σ • ·)).withDensity fun x : E ↦
      ENNReal.ofReal (exp (-(‖ν‖ ^ 2 / (2 * σ ^ 2))) * exp ⟪(σ ^ 2)⁻¹ • ν, x⟫)) := by
    rw [← hwd]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact hwd.trans (Measure.tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)).symm

/-- For `σ ≠ 0`, the norm of `σ Z` has the chi law with `finrank ℝ E` degrees of freedom and
scale `|σ|`, including in dimension zero. -/
theorem map_norm_smul_stdGaussian {σ : ℝ} (hσ : σ ≠ 0) :
    ((stdGaussian E).map (σ • ·)).map (fun x ↦ ‖x‖) = chiMeasure (Module.finrank ℝ E) |σ| := by
  rw [map_abs_smul_stdGaussian σ, Measure.map_map measurable_norm (by fun_prop)]
  have hcomp : ((fun x : E ↦ ‖x‖) ∘ (|σ| • ·)) = fun z : E ↦ |σ| * ‖z‖ := by
    funext z
    simp [norm_smul]
  rw [hcomp, stdGaussian_map_const_mul_norm E (abs_pos.2 hσ)]

/-- **Polar factorization of a scaled standard Gaussian.** For `σ ≠ 0`, the norm and direction of
`σ Z` are independent, with chi law of scale `|σ|` and uniform sphere law. -/
theorem map_norm_sphereDirection_smul_stdGaussian {σ : ℝ} (hσ : σ ≠ 0) (e : sphere (0 : E) 1) :
    ((stdGaussian E).map (σ • ·)).map (fun x ↦ (‖x‖, sphereDirection e x)) =
      (chiMeasure (Module.finrank ℝ E) |σ|).prod (uniformSphereMeasure E) := by
  have hpos : 0 < |σ| := abs_pos.2 hσ
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have hswap := congrArg (Measure.map fun p : sphere (0 : E) 1 × ℝ ↦ (|σ| * p.snd, p.fst))
    (stdGaussian_map_sphereDirection_prod_norm e)
  rw [Measure.map_map (by fun_prop) ((measurable_sphereDirection e).prodMk measurable_norm)]
    at hswap
  have hprod : ((uniformSphereMeasure E).prod (chiMeasure (Module.finrank ℝ E) 1)).map
      (fun p : sphere (0 : E) 1 × ℝ ↦ (|σ| * p.snd, p.fst)) =
      (chiMeasure (Module.finrank ℝ E) |σ|).prod (uniformSphereMeasure E) := by
    have h1 : (fun p : sphere (0 : E) 1 × ℝ ↦ (|σ| * p.snd, p.fst)) =
        Prod.map (|σ| * ·) id ∘ Prod.swap := rfl
    rw [h1, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      chiMeasure_map_const_mul hpos, mul_one]
  rw [hprod] at hswap
  rw [map_abs_smul_stdGaussian σ,
    Measure.map_map (measurable_norm.prodMk (measurable_sphereDirection e)) (by fun_prop), ← hswap]
  congr 1
  funext z
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_abs, Prod.mk.injEq, true_and]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · conv_lhs => rw [← norm_smul_sphereDirection e z]
    rw [smul_smul, sphereDirection_smul_of_pos e (mul_pos hpos (norm_pos_iff.2 hz))]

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
`r ↦ exp (-‖ν‖ ^ 2 / (2 * σ ^ 2)) * ∫ u, exp ⟪(r / σ ^ 2) • ν, u⟫ dσ(u)`. -/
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
      ((stdGaussian E).map fun z ↦ ν + σ • z).map (fun x ↦ ‖x‖) := by
    rw [Measure.fst, Measure.map_map measurable_fst hΦ]
    rfl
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
  have hΦ : Measurable fun x : E ↦ (‖x‖, sphereDirection e x) :=
    measurable_norm.prodMk (measurable_sphereDirection e)
  have hsnd : (((stdGaussian E).map fun z ↦ ν + σ • z).map
      fun x ↦ (‖x‖, sphereDirection e x)).snd =
      ((stdGaussian E).map fun z ↦ ν + σ • z).map (sphereDirection e) := by
    rw [Measure.snd, Measure.map_map measurable_snd hΦ]
    rfl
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

/-- Regular conditional law of direction given radius for a random vector with isotropic
multivariate Gaussian law `N(ν, v I)` (`v > 0`). -/
theorem condDistrib_sphereDirection_norm_multivariateGaussian_smul_one
    [Nonempty (sphere (0 : EuclideanSpace ℝ ι) 1)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} {ν : EuclideanSpace ℝ ι} {v : ℝ} (hv : 0 < v)
    (hX : HasLaw X (multivariateGaussian ν (v • (1 : Matrix ι ι ℝ))) P)
    (e : sphere (0 : EuclideanSpace ℝ ι) 1) :
    condDistrib (fun ω ↦ sphereDirection e (X ω)) (fun ω ↦ ‖X ω‖) P =ᵐ[P.map fun ω ↦ ‖X ω‖]
      vmfDirectionKernel ν √v := by
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_norm.comp_aemeasurable hX.aemeasurable)
    ((measurable_sphereDirection e).comp_aemeasurable hX.aemeasurable) ?_
  have h1 : P.map (fun ω ↦ (‖X ω‖, sphereDirection e (X ω))) =
      (P.map X).map (fun x ↦ (‖x‖, sphereDirection e x)) :=
    (AEMeasurable.map_map_of_aemeasurable
      (measurable_norm.prodMk (measurable_sphereDirection e)).aemeasurable hX.aemeasurable).symm
  have h2 : P.map (fun ω ↦ ‖X ω‖) = (P.map X).map (fun x ↦ ‖x‖) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_norm.aemeasurable hX.aemeasurable).symm
  change P.map (fun ω ↦ (‖X ω‖, sphereDirection e (X ω))) =
    (P.map fun ω ↦ ‖X ω‖) ⊗ₘ vmfDirectionKernel ν √v
  rw [h1, h2, hX.map_eq]
  exact map_norm_sphereDirection_multivariateGaussian_smul_one ν hv e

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
  rw [htilt, Measure.map_dirac, Measure.map_dirac, norm_one,
    show sphereDirection e (1 : ℝ) = e from sphereDirection_coe e e,
    vmfDirectionKernel_zero_left, Measure.compProd_const] at h
  have hev := congrArg (fun ν : Measure (ℝ × sphere (0 : ℝ) 1) ↦ ν ({1} ×ˢ {e})) h
  simp only [Measure.dirac_apply' _ ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    mem_prod, mem_singleton_iff, and_self, indicator_of_mem, Pi.one_apply, Measure.prod_prod,
    uniformSphereMeasure_singleton_of_finrank_eq_one (Module.finrank_self ℝ) e] at hev
  have hreal := congrArg ENNReal.toReal hev
  norm_num at hreal

end Checks

end TauCeti.Probability
