/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Distributions.Gibbs.Potential

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.Linearization
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gibbs.Talagrand
import TauCeti.Probability.Distributions.Gibbs.Translation

/-!
# Quadratic potentials and sharp functional inequalities

For `κ > 0` the Gibbs law `π` of the potential `V x = (κ / 2) ‖x‖²` on a finite-dimensional real
inner product space is the centred Gaussian law `N(0, κ⁻¹ I)`. The potential is `κ`-strongly convex,
and on a nontrivial space this law shows that the constants in the functional inequalities for
`κ`-strongly convex potentials cannot be improved.

The translate `ν` of `π` by `a` has density `exp (κ ⟪a, x⟫ - (κ / 2) ‖a‖²)` against `π`, and

`KL(ν ‖ π) = (κ / 2) ‖a‖²`,  `W₂(ν, π) = ‖a‖`,  `I(ν ‖ π) = κ² ‖a‖²`.

Hence Talagrand's inequality `W₂² ≤ (2 / κ) KL`, the entropy form `KL ≤ I / (2 κ)` of the
logarithmic Sobolev inequality and the HWI inequality `KL ≤ W₂ √I - (κ / 2) W₂²` are all
equalities at `ν`.

## Main results

* `TauCeti.gibbsMeasure_div_two_mul_norm_sq`: the Gibbs law of `(κ / 2) ‖x‖²` is the standard
  Gaussian law dilated by `(√κ)⁻¹`, and
  `TauCeti.gibbsMeasure_div_two_mul_norm_sq_eq_multivariateGaussian`: on Euclidean space it is
  `N(0, κ⁻¹ I)`.
* `TauCeti.klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq` and
  `TauCeti.relativeFisherInformation_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq`: the
  relative entropy and the relative Fisher information of a translate.
* `TauCeti.wassersteinEDist_sq_eq_mul_klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq`:
  equality in Talagrand's inequality, and
  `TauCeti.forall_wassersteinEDist_sq_le_klDiv_gibbsMeasure_div_two_mul_norm_sq_iff`: on
  a nontrivial space, the constants `K` with `W₂² ≤ K KL` for every law are those with
  `2 / κ ≤ K`.
* `TauCeti.toReal_klDiv_eq_wassersteinEDist_mul_sqrt_sub_gibbsMeasure_div_two_mul_norm_sq`:
  equality in the HWI inequality.
* `TauCeti.logSobolevInequality_gibbsMeasure_div_two_mul_norm_sq_iff` and
  `TauCeti.poincareInequality_gibbsMeasure_div_two_mul_norm_sq_iff`: on a nontrivial space, the
  admissible logarithmic Sobolev and Poincaré constants are those at least `κ⁻¹`.

## References

* N. Gozlan and C. Léonard, *Transport inequalities. A survey*, Markov Processes and Related
  Fields 16 (2010), 635–736, Section 7.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {κ : ℝ}

/-! ### The Gibbs law of a quadratic potential is Gaussian -/

/-- **The Gibbs law of `(κ / 2) ‖x‖²` is Gaussian.** For `κ > 0` it is the image of the standard
Gaussian law under the dilation by `(√κ)⁻¹`. -/
theorem gibbsMeasure_div_two_mul_norm_sq (hκ : 0 < κ) :
    gibbsMeasure (fun x : E ↦ κ / 2 * ‖x‖ ^ 2) = (stdGaussian E).map ((√κ)⁻¹ • ·) := by
  rw [gibbsMeasure_def, Measure.tilted_neg_div_two_mul_norm_sq volume hκ]

/-- On Euclidean space, the Gibbs law of `(κ / 2) ‖x‖²` with `κ > 0` is the centred Gaussian law
with covariance `κ⁻¹ I`. -/
theorem gibbsMeasure_div_two_mul_norm_sq_eq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hκ : 0 < κ) :
    gibbsMeasure (fun x : EuclideanSpace ℝ ι ↦ κ / 2 * ‖x‖ ^ 2) =
      multivariateGaussian 0 (κ⁻¹ • 1) := by
  rw [Probability.multivariateGaussian_smul_one_eq_tilted (inv_pos.2 hκ), gibbsMeasure_def]
  congr 1
  funext x
  rw [sub_zero]
  field_simp

/-- For `κ > 0`, the Gibbs law of `(κ / 2) ‖x‖²` is a probability measure. -/
private theorem isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (hκ : 0 < κ) :
    IsProbabilityMeasure (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) :=
  (convex_univ.strongConvexOn_div_two_mul_norm_sq κ).isProbabilityMeasure_gibbsMeasure hκ

/-! ### Translates -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The translate by `a` of the Gibbs law `π` of `(κ / 2) ‖x‖²` has density
`exp (κ ⟪a, x⟫ - (κ / 2) ‖a‖²)` against `π`. -/
theorem withDensity_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq [MeasurableAdd E]
    [(volume : Measure E).IsAddRightInvariant] (κ : ℝ) (a : E) :
    ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).withDensity fun x ↦
        ENNReal.ofReal (Real.exp (κ * ⟪a, x⟫ - κ / 2 * ‖a‖ ^ 2))) =
      (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a) := by
  rw [← withDensity_exp_sub_gibbsMeasure]
  congr 1
  funext x
  rw [norm_sub_sq_real, real_inner_comm]
  ring_nf

/-- The linear functions have mean zero under the Gibbs law of `(κ / 2) ‖x‖²`. -/
private theorem integral_inner_gibbsMeasure (hκ : 0 < κ) (a : E) :
    ∫ x, ⟪a, x⟫ ∂gibbsMeasure (fun x : E ↦ κ / 2 * ‖x‖ ^ 2) = 0 := by
  have h := integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [innerSL_apply_apply] at h
  rw [gibbsMeasure_div_two_mul_norm_sq hκ, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [real_inner_smul_right, integral_const_mul, h, mul_zero]

/-- **Relative entropy of a translate.** For `κ > 0`, the translate by `a` of the Gibbs law of
`(κ / 2) ‖x‖²` has relative entropy `(κ / 2) ‖a‖²`. -/
theorem klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq (hκ : 0 < κ) (a : E) :
    klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a))
        (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) =
      ENNReal.ofReal (κ / 2 * ‖a‖ ^ 2) := by
  have := isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (E := E) hκ
  have hsub (x : E) : κ / 2 * ‖x + a‖ ^ 2 - κ / 2 * ‖x‖ ^ 2 = κ * ⟪a, x⟫ + κ / 2 * ‖a‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
    ring
  have hi : Integrable (fun x : E ↦ κ * ⟪a, x⟫) (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) := by
    refine .const_mul (.const_inner a ?_) κ
    have h := (convex_univ.strongConvexOn_div_two_mul_norm_sq (H := E) κ)
      |>.integrable_norm_pow_gibbsMeasure hκ 1
    exact (integrable_norm_iff aestronglyMeasurable_id).1 (by simpa using h)
  have hinc : Integrable (fun x : E ↦ κ / 2 * ‖x + a‖ ^ 2 - κ / 2 * ‖x‖ ^ 2)
      (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) := by
    simp_rw [hsub]
    exact hi.add (integrable_const _)
  rw [hinc.klDiv_map_add_right_gibbsMeasure]
  simp_rw [hsub]
  rw [integral_add hi (integrable_const _), integral_const_mul, integral_inner_gibbsMeasure hκ]
  simp

/-- **Relative Fisher information of a translate.** For `κ > 0`, the density
`exp (κ ⟪a, x⟫ - (κ / 2) ‖a‖²)` of the translate by `a` of the Gibbs law of `(κ / 2) ‖x‖²` has
relative Fisher information `κ² ‖a‖²`. -/
theorem relativeFisherInformation_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq (hκ : 0 < κ)
    (a : E) :
    (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).relativeFisherInformation
        (fun x ↦ Real.exp (κ * ⟪a, x⟫ - κ / 2 * ‖a‖ ^ 2)) =
      ENNReal.ofReal (κ ^ 2 * ‖a‖ ^ 2) := by
  have := isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (E := E) hκ
  have hgrad (x : E) : ∇ (fun y : E ↦ κ * ⟪a, y⟫ - κ / 2 * ‖a‖ ^ 2) x = κ • a := by
    simp_rw [sub_eq_add_neg]
    rw [gradient_add_const, gradient_const_mul, gradient_inner_const_left, RCLike.conj_to_real]
  have hdiff : Differentiable ℝ fun x : E ↦ Real.exp (κ * ⟪a, x⟫ - κ / 2 * ‖a‖ ^ 2) :=
    (((innerSL ℝ a).differentiable.const_mul κ).sub_const _).exp
  have hmass : ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a)) univ = 1 := by
    simp [Measure.map_apply (measurable_add_const a) .univ]
  have hnorm : ‖κ • a‖ₑ ^ 2 = ENNReal.ofReal (κ ^ 2 * ‖a‖ ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp [norm_smul, mul_pow]
  -- The logarithmic gradient of the density is the constant `κ a`.
  rw [Measure.relativeFisherInformation_eq_lintegral_gradient_log _ hdiff]
  simp_rw [Real.log_exp, hgrad]
  rw [lintegral_const, withDensity_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq, hmass, hnorm,
    mul_one]

/-! ### Transport inequalities -/

/-- The quadratic Wasserstein distance from a translate by `a` of the Gibbs law of `(κ / 2) ‖x‖²`
to that law is `‖a‖`. -/
private theorem wassersteinEDist_map_add_right_gibbsMeasure (hκ : 0 < κ) (a : E) :
    wassersteinEDist 2 ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a))
      (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) = ‖a‖ₑ := by
  have := isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (E := E) hκ
  rw [wassersteinEDist_comm measurable_edist,
    wassersteinEDist_map_add_right_eq_enorm measurable_edist one_le_two]

/-- **Equality in Talagrand's inequality.** For `κ > 0`, every translate `ν` of the Gibbs law `π`
of `(κ / 2) ‖x‖²` satisfies `W₂(ν, π)² = (2 / κ) KL(ν ‖ π)`. -/
theorem wassersteinEDist_sq_eq_mul_klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq
    (hκ : 0 < κ) (a : E) :
    wassersteinEDist 2 ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a))
        (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) ^ 2 =
      ENNReal.ofReal (2 / κ) * klDiv ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a))
        (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) := by
  rw [wassersteinEDist_map_add_right_gibbsMeasure hκ,
    klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  field_simp

/-- **Sharpness of Talagrand's inequality.** On a nontrivial space and for `κ > 0`, the Gibbs law
`π` of `(κ / 2) ‖x‖²` satisfies `W₂(ν, π)² ≤ K KL(ν ‖ π)` for every probability measure `ν` exactly
when `2 / κ ≤ K`. -/
theorem forall_wassersteinEDist_sq_le_klDiv_gibbsMeasure_div_two_mul_norm_sq_iff [Nontrivial E]
    (hκ : 0 < κ) {K : ℝ} :
    (∀ ν : Measure E, IsProbabilityMeasure ν →
      wassersteinEDist 2 ν (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) ^ 2 ≤
        ENNReal.ofReal K * klDiv ν (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2)) ↔ 2 / κ ≤ K := by
  refine ⟨fun h ↦ ?_, fun hK ν hν ↦ (wassersteinEDist_sq_le_klDiv_gibbsMeasure hκ
    (convex_univ.strongConvexOn_div_two_mul_norm_sq κ) ν).trans (by gcongr)⟩
  have := isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (E := E) hκ
  obtain ⟨a, ha⟩ := exists_norm_eq E zero_le_one
  have h1 := h ((gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (· + a))
    ((Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).2 inferInstance)
  rw [wassersteinEDist_sq_eq_mul_klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ,
    klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ, ha, one_pow, mul_one,
    ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
    at h1
  exact (ENNReal.ofReal_le_ofReal_iff' (p := 2 / κ)).1 h1 |>.resolve_right
    (not_le.2 (by positivity))

/-- **Equality in the HWI inequality.** For `κ > 0`, let `π` be the Gibbs law of `(κ / 2) ‖x‖²` and
`ν` its translate by `a`, with density `exp (κ ⟪a, x⟫ - (κ / 2) ‖a‖²)`. Then
`KL(ν ‖ π) = W₂(ν, π) √I(ν ‖ π) - (κ / 2) W₂(ν, π)²`, where `I` is the relative Fisher
information. -/
theorem toReal_klDiv_eq_wassersteinEDist_mul_sqrt_sub_gibbsMeasure_div_two_mul_norm_sq
    (hκ : 0 < κ) (a : E) :
    let π := gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2
    let h := fun x : E ↦ Real.exp (κ * ⟪a, x⟫ - κ / 2 * ‖a‖ ^ 2)
    let ν := π.withDensity fun x ↦ ENNReal.ofReal (h x)
    (klDiv ν π).toReal =
      (wassersteinEDist 2 ν π).toReal * √(π.relativeFisherInformation h).toReal -
        κ / 2 * (wassersteinEDist 2 ν π).toReal ^ 2 := by
  intro π h ν
  have hν : ν = π.map (· + a) := withDensity_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq κ a
  have hKL : (klDiv ν π).toReal = κ / 2 * ‖a‖ ^ 2 := by
    rw [hν, klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ,
      ENNReal.toReal_ofReal (by positivity)]
  have hW : (wassersteinEDist 2 ν π).toReal = ‖a‖ := by
    rw [hν, wassersteinEDist_map_add_right_gibbsMeasure hκ, toReal_eNorm]
  have hI : √(π.relativeFisherInformation h).toReal = κ * ‖a‖ := by
    rw [relativeFisherInformation_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq hκ,
      ENNReal.toReal_ofReal (by positivity), ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hKL, hW, hI]
  ring

/-! ### Logarithmic Sobolev and Poincaré inequalities -/

/-- **Equality in the entropy form of the logarithmic Sobolev inequality.** For `κ > 0`, the
translate `ν` by `a` of the Gibbs law `π` of `(κ / 2) ‖x‖²`, with density
`exp (κ ⟪a, x⟫ - (κ / 2) ‖a‖²)`, satisfies `KL(ν ‖ π) = I(ν ‖ π) / (2 κ)`. -/
theorem klDiv_eq_mul_relativeFisherInformation_gibbsMeasure_div_two_mul_norm_sq (hκ : 0 < κ)
    (a : E) :
    let π := gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2
    let h := fun x : E ↦ Real.exp (κ * ⟪a, x⟫ - κ / 2 * ‖a‖ ^ 2)
    klDiv (π.withDensity fun x ↦ ENNReal.ofReal (h x)) π =
      ENNReal.ofReal (κ⁻¹ / 2) * π.relativeFisherInformation h := by
  dsimp only
  rw [withDensity_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq,
    relativeFisherInformation_exp_inner_sub_gibbsMeasure_div_two_mul_norm_sq hκ,
    klDiv_map_add_right_gibbsMeasure_div_two_mul_norm_sq hκ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The dilation by `√κ` maps the Gibbs law of `(κ / 2) ‖x‖²` to the standard Gaussian law. -/
private theorem map_sqrt_smul_gibbsMeasure (hκ : 0 < κ) :
    (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).map (√κ • ·) = stdGaussian E := by
  rw [gibbsMeasure_div_two_mul_norm_sq hκ, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  funext x
  simp [smul_smul, (Real.sqrt_pos.2 hκ).ne']

/-- If a functional inequality `P μ C` scales like `C ↦ c² C` under the dilation of `μ` by `c`, and
holds for the standard Gaussian law only with constants `C ≥ 1`, then it holds for the Gibbs law of
`(κ / 2) ‖x‖²` only with constants `C ≥ κ⁻¹`. -/
private theorem inv_le_of_gibbsMeasure_div_two_mul_norm_sq {P : Measure E → ℝ → Prop}
    (hsmul : ∀ {μ : Measure E} {C c : ℝ}, P μ C → P (μ.map (c • ·)) (c ^ 2 * C))
    (hstd : ∀ {C : ℝ}, P (stdGaussian E) C → 1 ≤ C) (hκ : 0 < κ) {C : ℝ}
    (h : P (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2) C) : κ⁻¹ ≤ C := by
  have h1 := hsmul (c := √κ) h
  rw [map_sqrt_smul_gibbsMeasure hκ, Real.sq_sqrt hκ.le] at h1
  exact (inv_le_iff_one_le_mul₀' hκ).2 (hstd h1)

/-- **Sharpness of the Bakry–Émery logarithmic Sobolev constant.** On a nontrivial space and for
`κ > 0`, the Gibbs law of `(κ / 2) ‖x‖²` satisfies the logarithmic Sobolev inequality with constant
`C` exactly when `κ⁻¹ ≤ C`. -/
theorem logSobolevInequality_gibbsMeasure_div_two_mul_norm_sq_iff [Nontrivial E] (hκ : 0 < κ)
    {C : ℝ} :
    (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).LogSobolevInequality C ↔ κ⁻¹ ≤ C := by
  refine ⟨inv_le_of_gibbsMeasure_div_two_mul_norm_sq (·.map_smul)
    (Probability.logSobolevInequality_stdGaussian_iff E).1 hκ, fun h ↦ ?_⟩
  rw [gibbsMeasure_div_two_mul_norm_sq hκ]
  refine ((Probability.logSobolevInequality_stdGaussian E).map_smul (a := (√κ)⁻¹)).mono ?_
  rwa [inv_pow, Real.sq_sqrt hκ.le, mul_one]

/-- **Sharpness of the Poincaré constant of strongly log-concave laws.** On a nontrivial space and
for `κ > 0`, the Gibbs law of `(κ / 2) ‖x‖²` satisfies the Poincaré inequality with constant `C`
exactly when `κ⁻¹ ≤ C`. -/
theorem poincareInequality_gibbsMeasure_div_two_mul_norm_sq_iff [Nontrivial E] (hκ : 0 < κ)
    {C : ℝ} :
    (gibbsMeasure fun x : E ↦ κ / 2 * ‖x‖ ^ 2).PoincareInequality C ↔ κ⁻¹ ≤ C := by
  have := isProbabilityMeasure_gibbsMeasure_div_two_mul_norm_sq (E := E) hκ
  exact ⟨inv_le_of_gibbsMeasure_div_two_mul_norm_sq (·.map_smul)
    (Probability.poincareInequality_stdGaussian_iff E).1 hκ, fun h ↦
    ((logSobolevInequality_gibbsMeasure_div_two_mul_norm_sq_iff hκ).2 h).poincareInequality⟩

end TauCeti
