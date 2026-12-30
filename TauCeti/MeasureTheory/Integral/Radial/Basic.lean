/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Normed.MulAction

/-!
# Quadratic forms against radial weights

Averaging a bilinear form on the diagonal over a sphere replaces it by its orthonormal trace
divided by the dimension. Polar integration therefore reduces a quadratic form against a radial
weight on a ball to a scalar second moment, for any additive Haar measure and any centre.
No symmetry or sign condition on the form is needed.
This is useful for integrating quadratic Taylor terms against radial test functions.

More generally, an integrable function `F` whose mean over the sphere of radius `r` about the origin
is `h r` for every `r > 0` has the same integral as the radial function `x ↦ h ‖x‖`. If `F` is not
integrable this can fail, since `x ↦ h ‖x‖` may still be integrable with a nonzero integral. The
spherical calculation for a bilinear form uses the mixed second moments of the uniform sphere law.

## Main results

* `TauCeti.integrable_comp_norm_of_integral_uniformSphereMeasure`,
  `TauCeti.integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure`: integrability and
  integral of the radial function given by the spherical means of a function.
* `TauCeti.integral_toSphere_bilinear_self`: the integral of a bilinear form on the diagonal over
  the unit sphere.
* `MeasureTheory.Measure.integral_bilinear_self_mul_radial`,
  `MeasureTheory.Measure.setIntegral_ball_bilinear_self_mul_radial`: its integral against a radial
  weight over the space and over a ball.
* `MeasureTheory.Measure.integral_comp_norm_mul_sq_inner_div_norm`: the integral of
  `(⟪e, x⟫ / ‖x‖)²`, the square of the cosine of the polar angle, against a radial weight.
-/

public section

noncomputable section

open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} [Fintype ι]

omit [Nontrivial E] in
/-- Spherical means of an integrable function are integrable: if `F` is integrable and has mean
`h r` over the sphere of radius `r` about the origin for every `r > 0`, then the radial function
`x ↦ h ‖x‖` is integrable. -/
theorem integrable_comp_norm_of_integral_uniformSphereMeasure {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : E → G} {h : ℝ → G}
    (havg : ∀ r, 0 < r →
      ∫ ω : sphere (0 : E) 1, F (r • (ω : E)) ∂Probability.uniformSphereMeasure E = h r)
    (hF : Integrable F μ) : Integrable (fun x ↦ h ‖x‖) μ := by
  have hFv : Integrable F volume := by
    rw [Measure.isAddLeftInvariant_eq_smul volume μ]
    exact hF.smul_measure_nnreal
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  refine Integrable.smul_measure_nnreal ?_
  -- In polar coordinates the spherical means are the integrals over the first factor.
  have hint : Integrable (fun r : Ioi (0 : ℝ) ↦ h r)
      (Measure.volumeIoiPow (finrank ℝ E - 1)) := by
    refine (((integrable_iff_integrable_prod_toSphere F).1 hFv).integral_prod_right.smul
      ((volume : Measure E).toSphere univ)⁻¹.toReal).congr (ae_of_all _ fun r ↦ ?_)
    rw [Pi.smul_apply, ← integral_smul_measure, ← Probability.uniformSphereMeasure_def,
      havg r r.property]
  refine (integrable_iff_integrable_prod_toSphere _).2
    ((hint.comp_snd (volume : Measure E).toSphere).congr (ae_of_all _ fun p ↦ ?_))
  simp only [norm_smul_of_mem_sphere (le_of_lt p.snd.property)]

/-- **A function has the same integral as its spherical means.** If the mean of `F` over the sphere
of radius `r` about the origin is `h r` for every `r > 0`, then `F` and the radial function
`x ↦ h ‖x‖` have the same integral. Integrability of `F` is only needed when `x ↦ h ‖x‖` is
integrable: otherwise neither function is integrable. -/
theorem integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure {μ : Measure E}
    [μ.IsAddHaarMeasure] {F : E → G} {h : ℝ → G}
    (havg : ∀ r, 0 < r →
      ∫ ω : sphere (0 : E) 1, F (r • (ω : E)) ∂Probability.uniformSphereMeasure E = h r)
    (hF : Integrable (fun x ↦ h ‖x‖) μ → Integrable F μ) :
    ∫ x, F x ∂μ = ∫ x, h ‖x‖ ∂μ := by
  by_cases hG : CompleteSpace G
  swap
  · rw [integral_of_not_completeSpace hG, integral_of_not_completeSpace hG]
  by_cases hh : Integrable (fun x ↦ h ‖x‖) μ
  swap
  · rw [integral_undef hh, integral_undef
      (mt (integrable_comp_norm_of_integral_uniformSphereMeasure havg) hh)]
  have key {f : E → G} (hf : Integrable f μ) : Integrable f volume := by
    rw [Measure.isAddLeftInvariant_eq_smul volume μ]
    exact hf.smul_measure_nnreal
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_eq_integral_Ioi_integral_toSphere F (key (hF hh)),
    integral_eq_integral_Ioi_integral_toSphere _ (key hh)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [norm_smul_of_mem_sphere (le_of_lt hr)]
  rw [← havg r hr, Probability.uniformSphereMeasure_def, ← average_eq', integral_average]

/-- The surface integral of a bilinear form on the diagonal is the surface area times its
orthonormal trace divided by the dimension. -/
theorem integral_toSphere_bilinear_self (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∫ x : sphere (0 : E) 1, B (x : E) (x : E) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ *
        ((∑ i, B (b i) (b i)) / (finrank ℝ E : ℝ)) := by
  have h := Probability.integral_bilinear_self_uniformSphereMeasure b B
  rw [Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul] at h
  have hs : (volume : Measure E).toSphere.real univ ≠ 0 :=
    (volume : Measure E).toSphere_real_univ_pos.ne'
  exact (inv_mul_eq_iff_eq_mul₀ hs).mp h

omit [Nontrivial E] in
/-- The integral of a bilinear form on the diagonal against a radial weight is its orthonormal trace
divided by the dimension, times the second moment of the weight. The weight is arbitrary: if
`x ↦ ‖x‖ ^ 2 * w ‖x‖` is not integrable, both sides are zero. -/
theorem _root_.MeasureTheory.Measure.integral_bilinear_self_mul_radial (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (w : ℝ → ℝ) :
    ∫ x, B x x * w ‖x‖ ∂μ =
      ((∑ i, B (b i) (b i)) / (finrank ℝ E : ℝ)) * ∫ x, ‖x‖ ^ 2 * w ‖x‖ ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  by_cases hF : Integrable (fun x ↦ B x x * w ‖x‖) μ
  · rw [← integral_const_mul]
    refine integral_eq_integral_comp_norm_of_integral_uniformSphereMeasure
      (h := fun r ↦ (∑ i, B (b i) (b i)) / (finrank ℝ E : ℝ) * (r ^ 2 * w r))
      (fun r hr ↦ ?_) fun _ ↦ hF
    rw [← Probability.integral_bilinear_self_uniformSphereMeasure b B, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul_of_mem_sphere hr.le]
    ring
  · -- `B x x * w ‖x‖` is `‖x‖ ^ 2 * w ‖x‖` times the bounded function `B x x / ‖x‖ ^ 2`.
    rw [integral_undef hF, integral_undef, mul_zero]
    refine fun hw ↦ hF ((hw.mul_bdd (c := ‖B‖) (g := fun x ↦ B x x / ‖x‖ ^ 2)
      (((B.continuous.clm_apply continuous_id).measurable.div
        (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)).congr
        (ae_of_all _ fun x ↦ ?_))
    · rw [norm_div, norm_pow, norm_norm]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      simpa [pow_two, mul_assoc] using B.le_opNorm₂ x x
    · rcases eq_or_ne x 0 with rfl | hx
      · simp
      · field_simp [norm_ne_zero_iff.2 hx]

omit [Nontrivial E] in
/-- The integral of a bilinear form on the diagonal against a radial weight on a ball is its
orthonormal trace divided by the dimension, times the second moment of the weight on that ball. The
radius may be arbitrary, including nonpositive radii. -/
theorem _root_.MeasureTheory.Measure.setIntegral_ball_bilinear_self_mul_radial (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (a : E) (w : ℝ → ℝ)
    (R : ℝ) :
    ∫ x in ball a R, B (x - a) (x - a) * w ‖x - a‖ ∂μ =
      ((∑ i, B (b i) (b i)) / (finrank ℝ E : ℝ)) *
        ∫ x in ball a R, ‖x - a‖ ^ 2 * w ‖x - a‖ ∂μ := by
  rw [setIntegral_ball_eq_setIntegral_ball_zero_add _ a R,
    setIntegral_ball_eq_setIntegral_ball_zero_add _ a R]
  simp only [add_sub_cancel_right]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have h (f : E → ℝ) (x : E) : (ball 0 R).indicator (fun x ↦ f x * w ‖x‖) x =
      f x * (Iio R).indicator w ‖x‖ := by
    by_cases hx : ‖x‖ < R <;> simp [hx]
  simp only [h]
  exact μ.integral_bilinear_self_mul_radial b B ((Iio R).indicator w)

omit [Nontrivial E] in
/-- The square of `cos θ = ⟪e, x⟫ / ‖x‖` has mean `‖e‖² / n` against every radial weight. -/
theorem _root_.MeasureTheory.Measure.integral_comp_norm_mul_sq_inner_div_norm (μ : Measure E)
    [μ.IsAddHaarMeasure] (w : ℝ → ℝ) (e : E) :
    ∫ x, w ‖x‖ * (⟪e, x⟫ / ‖x‖) ^ 2 ∂μ = ‖e‖ ^ 2 / finrank ℝ E * ∫ x, w ‖x‖ ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim _ (0 : E)]
  have h := μ.integral_bilinear_self_mul_radial (stdOrthonormalBasis ℝ E)
    ((innerSL ℝ e).smulRight (innerSL ℝ e)) fun r ↦ w r / r ^ 2
  have hsum : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, stdOrthonormalBasis ℝ E i⟫ = ‖e‖ ^ 2 := by
    simp only [← pow_two]
    exact (stdOrthonormalBasis ℝ E).sum_sq_inner_left e
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
    hsum] at h
  convert h using 2
  · ext x
    ring
  · refine integral_congr_ae ?_
    filter_upwards [μ.ae_ne 0] with x hx
    field_simp [norm_ne_zero_iff.2 hx]

end TauCeti
