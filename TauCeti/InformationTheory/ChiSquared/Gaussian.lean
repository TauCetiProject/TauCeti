/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.InformationTheory.ChiSquared.Mixture

import TauCeti.Probability.Distributions.Gaussian.HeatKernel
import TauCeti.Probability.Distributions.Tilted

/-!
# Chi-squared divergence of Gaussian laws

Equal-variance Gaussian laws have an exponential formula for one plus their chi-squared
divergence. For mixtures with isotropic noise, the corresponding formula averages an
exponential of the inner product between independently drawn locations.

The scalar calculation uses `TauCeti.Probability.withDensity_exp_mul_sub_gaussianReal`.
The mixture calculation uses the isotropic Gaussian density in its heat-kernel form.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, p. 87.
* Yu. I. Ingster and I. A. Suslina, *Nonparametric Goodness-of-Fit Testing under Gaussian Models*,
  Springer, 2003, §1.4.3.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-- One plus the chi-squared divergence between real Gaussians of common nonzero variance
is the exponential of the squared separation of their means divided by the variance. -/
theorem one_add_chiSqDiv_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    1 + chiSqDiv (gaussianReal a v) (gaussianReal b v) =
      ENNReal.ofReal (exp ((a - b) ^ 2 / v)) := by
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  let t : ℝ := (a - b) / (v : ℝ)
  let Q := gaussianReal b v
  let weight (s x : ℝ) := ENNReal.ofReal (exp (s * x - (b * s + (v : ℝ) * s ^ 2 / 2)))
  have hd (s : ℝ) : Q.withDensity (weight s) = gaussianReal (b + (v : ℝ) * s) v :=
    Probability.withDensity_exp_mul_sub_gaussianReal b v s
  have hm : b + (v : ℝ) * t = a := by
    dsimp [t]
    field_simp
    ring
  have hnorm : ∫⁻ x, weight (2 * t) x ∂Q = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hd, measure_univ]
  have hs (x : ℝ) : weight t x ^ 2 =
      ENNReal.ofReal (exp ((a - b) ^ 2 / v)) * weight (2 * t) x := by
    simp only [weight, pow_two, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    dsimp [t]
    field_simp
    ring
  have hw (s : ℝ) : Measurable (weight s) := by
    dsimp [weight]
    fun_prop
  rw [one_add_chiSqDiv_eq_lintegral_sq_of_withDensity_eq ((hd t).trans
    (congrArg (gaussianReal · v) hm)), lintegral_congr hs, lintegral_const_mul _ (hw _), hnorm,
    mul_one]

section Isotropic

variable {ι : Type*} [Fintype ι]

/-- For positive variance, the likelihood ratio of an isotropic Gaussian shift relative to
the centred law. -/
private noncomputable def locationRatio (v : ℝ) (a x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (exp ((⟪a, x⟫ - ‖a‖ ^ 2 / 2) / v))

private theorem measurable_locationRatio (v : ℝ) :
    Measurable (locationRatio (ι := ι) v).uncurry := by
  unfold locationRatio Function.uncurry
  fun_prop

variable [DecidableEq ι]

/-- Weighting a centred isotropic Gaussian by the likelihood ratio gives the shifted law. -/
private theorem withDensity_locationRatio {v : ℝ} (hv : 0 < v) (a : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ))).withDensity (locationRatio v a) =
      multivariateGaussian a (v • 1) := by
  rw [Probability.multivariateGaussian_smul_one_eq_withDensity_heatKernel hv,
    Probability.multivariateGaussian_smul_one_eq_withDensity_heatKernel hv]
  have hK : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (heatKernel (v / 2) (x - 0))) :=
    ((contDiff_heatKernel (k := 0) _).continuous.measurable.comp
      (measurable_id.sub measurable_const)).ennreal_ofReal
  have hR : Measurable (locationRatio v a) :=
    (measurable_locationRatio v).of_uncurry_left
  rw [← withDensity_mul volume hK hR]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hexp : -‖x‖ ^ 2 / (4 * (v / 2)) + (⟪a, x⟫ - ‖a‖ ^ 2 / 2) / v =
      -‖x - a‖ ^ 2 / (4 * (v / 2)) := by
    rw [norm_sub_sq_real, real_inner_comm x a]
    field_simp
    ring
  rw [Pi.mul_apply, sub_zero, locationRatio,
    ← ENNReal.ofReal_mul (heatKernel_pos (half_pos hv) x).le]
  congr 1
  rw [heatKernel_apply, heatKernel_apply, mul_assoc, ← exp_add, hexp]

/-- The overlap of two shift likelihood ratios against centred isotropic Gaussian noise. -/
private theorem lintegral_locationRatio_mul {v : ℝ} (hv : 0 ≤ v)
    (a b : EuclideanSpace ℝ ι) :
    ∫⁻ x, locationRatio v a x * locationRatio v b x
        ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      ENNReal.ofReal (exp (⟪a, b⟫ / v)) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [locationRatio]
  have hs (x : EuclideanSpace ℝ ι) : locationRatio v a x * locationRatio v b x =
      ENNReal.ofReal (exp (⟪a, b⟫ / v)) * locationRatio v (a + b) x := by
    simp only [locationRatio, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    rw [inner_add_left, norm_add_sq_real]
    ring
  have hR : Measurable (locationRatio v (a + b)) :=
    (measurable_locationRatio v).of_uncurry_left
  rw [lintegral_congr hs, lintegral_const_mul _ hR]
  have hnorm : ∫⁻ x, locationRatio v (a + b) x
      ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      withDensity_locationRatio hv, measure_univ]
  rw [hnorm, mul_one]

/-- One plus the chi-squared divergence of a Gaussian location mixture from the centred law
is the mean of `exp (⟪a, b⟫ / ε^2)` over independent locations `a, b` from the mixing law. -/
theorem one_add_chiSqDiv_gaussianMixture {ε : ℝ} (hε : ε ≠ 0)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] :
    1 + chiSqDiv
        (prior.bind fun a ↦ multivariateGaussian a (ε ^ 2 • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian 0 (ε ^ 2 • (1 : Matrix ι ι ℝ))) =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (exp (⟪a, b⟫ / ε ^ 2)) ∂prior ∂prior := by
  have hv : 0 < ε ^ 2 := by positivity
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) (ε ^ 2 • 1)
  have hm : Measurable fun a ↦ Q.withDensity (locationRatio (ε ^ 2) a) :=
    measurable_withDensity (measurable_locationRatio _)
  have : IsProbabilityMeasure (prior.bind fun a ↦ Q.withDensity (locationRatio (ε ^ 2) a)) :=
    ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
      simp only [Q, withDensity_locationRatio hv, measure_univ, lintegral_const, mul_one]⟩
  conv_lhs =>
    rw [← funext (withDensity_locationRatio (ι := ι) hv)]
  rw [one_add_chiSqDiv_bind_withDensity prior Q (measurable_locationRatio _).aemeasurable]
  exact lintegral_congr fun a ↦ lintegral_congr (lintegral_locationRatio_mul hv.le a)

end Isotropic

end TauCeti
