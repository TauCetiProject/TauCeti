/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HalfSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Hardy.VectorField
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hardy's inequality for the distance to a hyperplane

Let `e` be a vector of a Euclidean space `E` and `H = {x | ⟪e, x⟫ > 0}`. Every compactly supported
real `C¹` function `u` on `E` that vanishes on the hyperplane `⟪e, x⟫ = 0` satisfies
`¼ ‖e‖² ∫_H u² / ⟪e, x⟫² ≤ ∫_H ‖Du‖²`. If `e` is a unit vector, `⟪e, x⟫` is the distance from
`x ∈ H` to the hyperplane. The values of `u` on the hyperplane matter when `e ≠ 0`: if
`u` is not zero at one of its points, the left side is infinite.

The proof applies the vector field form of Hardy's inequality on `H`
(`ContDiff.setIntegral_hardy_vectorField_le`) to the field `F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e`, `δ > 0`.
Since `div F - ‖F‖² = ¼ ‖e‖² (⟪e, x⟫ + δ)⁻²`, this is the inequality with the weight
`(⟪e, x⟫ + δ)⁻²`. Then `δ` tends to `0`. For the divergence, the integral is taken along the lines
in the direction `e`.

## Main results

* `ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le`: the inequality for integrals
  with values in `[0, ∞]`.
* `ContDiff.integrableOn_sq_div_inner_sq` and `ContDiff.hardy_inner_sq_openHalfSpace_le`: the
  weighted square is integrable, and the inequality for real integrals.
* `TauCeti.setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top`: the weighted integral is infinite when
  `u` is continuous and not zero at a point of the hyperplane.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 327 (the one-dimensional inequality, whose case `p = 2` is the inequality on `(0, ∞)`).
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015 (Hardy inequalities for the distance to the boundary).
* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, for the notion of strict stability in which
  the inequality on a half-space is used.
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {e : E} {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_openHalfSpace (e : E) : MeasurableSet (openHalfSpace e : Set E) :=
  (openHalfSpace e).isOpen.measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
/-- The field `F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e` is `C¹` where `⟪e, x⟫ + δ ≠ 0`, and there
`div F = ½ ‖e‖² (⟪e, x⟫ + δ)⁻²`. -/
private theorem contDiffAt_trace_hyperplaneField {δ : ℝ} {x : E}
    (hx : ⟪e, x⟫_ℝ + δ ≠ 0) :
    ContDiffAt ℝ 1 (fun y : E ↦ (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x ∧
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y : E ↦ (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x : E →ₗ[ℝ] E) =
        ‖e‖ ^ 2 / 2 * ((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ := by
  have hx0 : innerSL ℝ e x + δ ≠ 0 := by rwa [innerSL_apply_apply]
  refine ⟨(contDiffAt_const.mul (((innerSL ℝ e).contDiff.contDiffAt.add contDiffAt_const).inv
    hx0)).smul contDiffAt_const, ?_⟩
  have hA := ((hasDerivAt_inv hx0).comp_hasFDerivAt x
    ((innerSL ℝ e).hasFDerivAt.add_const δ)).const_mul (-(1 / 2))
  simp only [Function.comp_apply] at hA
  rw [trace_fderiv_smul_const hA.differentiableAt, hA.fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

/-- Hardy's inequality on the half-space with the weight `(⟪e, x⟫ + δ)⁻²`, `δ > 0`. -/
private theorem hardy_inner_add_sq_halfSpace (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x in openHalfSpace e, ENNReal.ofReal (‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2)) ∂μ ≤
      ENNReal.ofReal (∫ x in openHalfSpace e, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  have hHm := measurableSet_openHalfSpace e
  have hpos (x : E) (hx : x ∈ closure (openHalfSpace e : Set E)) : ⟪e, x⟫_ℝ + δ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (closure_openHalfSpace_subset e hx) hδ).ne'
  have h := hu.setIntegral_hardy_vectorField_le (μ := μ) hc hHm
    (fun x hx ↦ h0 x (frontier_openHalfSpace_subset e hx))
    fun x hx ↦ (contDiffAt_trace_hyperplaneField (hpos x hx.2)).1
  -- The potential of the field is `div F - ‖F‖² = ¼ ‖e‖² (⟪e, x⟫ + δ)⁻²`.
  have hV : EqOn (fun x ↦ (LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦
      (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x : E →ₗ[ℝ] E) -
        ‖(-(1 / 2) * (innerSL ℝ e x + δ)⁻¹) • e‖ ^ 2) * u x ^ 2)
      (fun x ↦ ‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2)) (openHalfSpace e : Set E) := by
    intro x hx
    beta_reduce
    rw [(contDiffAt_trace_hyperplaneField (hpos x (subset_closure hx))).2, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, innerSL_apply_apply, ← inv_pow]
    ring
  rw [setIntegral_congr_fun hHm hV] at h
  have hcont : ContinuousOn (fun x : E ↦ ‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2))
      (tsupport u ∩ closure (openHalfSpace e : Set E)) := by
    refine continuousOn_const.mul (.mul (.inv₀ (by fun_prop) ?_) (hu.continuous.pow 2).continuousOn)
    exact fun x hx ↦ pow_ne_zero 2 (hpos x hx.2)
  have hi : IntegrableOn (fun x : E ↦ ‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2))
      (openHalfSpace e) μ :=
    (hcont.integrableOn_compact (hc.isCompact.inter_right isClosed_closure)).of_forall_sdiff_eq_zero
      hHm fun x hx ↦ by
        have hx' : x ∉ tsupport u := fun h ↦ hx.2 ⟨h, subset_closure hx.1⟩
        simp [image_eq_zero_of_notMem_tsupport hx']
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- **Hardy's inequality on a half-space**, as an inequality in `[0, ∞]`. Let `u` be a compactly
supported real `C¹` function vanishing on the hyperplane `⟪e, x⟫ = 0`. Then
`¼ ‖e‖² ∫ u² / ⟪e, x⟫² ≤ ∫ ‖Du‖²` for the integrals over the half-space `⟪e, x⟫ > 0`. The measure
can be any additive Haar measure. -/
theorem ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    ENNReal.ofReal (‖e‖ ^ 2 / 4) *
        ∫⁻ x in openHalfSpace e, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ ≤
      ENNReal.ofReal (∫ x in openHalfSpace e, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  have hcont : Continuous fun x : E ↦ ⟪e, x⟫_ℝ := continuous_const.inner continuous_id
  let G (k : ℕ) (x : E) : ℝ := ‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + 1 / ((k : ℝ) + 1)) ^ 2)⁻¹ * u x ^ 2)
  have hGm (k : ℕ) : Measurable (G k) :=
    (((hcont.measurable.add_const _).pow_const 2).inv.mul
      (hu.continuous.measurable.pow_const 2)).const_mul _
  -- Let `δ = 1 / (k + 1)` tend to `0`, by Fatou's lemma.
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_openHalfSpace e) fun x hx ↦ ?_).trans
    ((lintegral_liminf_le (u := atTop) fun k ↦ (hGm k).ennreal_ofReal).trans
      (liminf_le_of_le (by isBoundedDefault) fun a ha ↦ ?_))
  · have hx : 0 < ⟪e, x⟫_ℝ := mem_openHalfSpace.1 hx
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (G k x)) atTop
        (𝓝 (ENNReal.ofReal (‖e‖ ^ 2 / 4 * (((⟪e, x⟫_ℝ + 0) ^ 2)⁻¹ * u x ^ 2)))) :=
      ENNReal.tendsto_ofReal ((((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow
        2).inv₀ (by simpa using hx.ne')).mul_const _ |>.const_mul _)
    rw [hlim.liminf_eq, add_zero, ENNReal.ofReal_mul (by positivity),
      ofReal_inv_pow_mul_eq_inv_enorm_pow_mul hx]
  · obtain ⟨k, hk⟩ := ha.exists
    exact hk.trans (hardy_inner_add_sq_halfSpace hu hc h0 (by positivity))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The two forms of the weighted integral over the half-space. -/
private theorem setLIntegral_ofReal_sq_div_inner_sq :
    ∫⁻ x in openHalfSpace e, ENNReal.ofReal (u x ^ 2 / ⟪e, x⟫_ℝ ^ 2) ∂μ =
      ∫⁻ x in openHalfSpace e, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ := by
  refine setLIntegral_congr_fun (measurableSet_openHalfSpace e) fun x hx ↦ ?_
  rw [div_eq_inv_mul, ofReal_inv_pow_mul_eq_inv_enorm_pow_mul (mem_openHalfSpace.1 hx)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Normalizing `e ≠ 0` multiplies `⟪e, x⟫` by `‖e‖⁻¹`, which can be moved to `u`. -/
private theorem sq_div_inner_sq_eq_normalize (he : e ≠ 0) (x : E) :
    u x ^ 2 / ⟪e, x⟫_ℝ ^ 2 = (‖e‖⁻¹ * u x) ^ 2 / ⟪‖e‖⁻¹ • e, x⟫_ℝ ^ 2 := by
  rw [real_inner_smul_left, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.2 he)))]

/-- If the compactly supported `C¹` function `u` vanishes on the hyperplane `⟪e, x⟫ = 0`, then
`u² / ⟪e, x⟫²` is integrable over the half-space `⟪e, x⟫ > 0`. -/
theorem ContDiff.integrableOn_sq_div_inner_sq (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    IntegrableOn (fun x ↦ u x ^ 2 / ⟪e, x⟫_ℝ ^ 2) (openHalfSpace e) μ := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  refine (lintegral_ofReal_ne_top_iff_integrable (f := fun x ↦ u x ^ 2 / ⟪e, x⟫_ℝ ^ 2)
    ((hu.continuous.measurable.pow_const 2).div ((continuous_const.inner
      continuous_id).measurable.pow_const 2)).aestronglyMeasurable
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))).1 fun h ↦ ?_
  have := hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (μ := μ) hc h0
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  rw [← setLIntegral_ofReal_sq_div_inner_sq, h,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at this
  exact ENNReal.ofReal_ne_top (top_le_iff.1 this)

/-- **Hardy's inequality on a half-space.** Let `u` be a compactly supported real `C¹` function
vanishing on the hyperplane `⟪e, x⟫ = 0`. Then `¼ ‖e‖² ∫ u² / ⟪e, x⟫² ≤ ∫ ‖Du‖²` for the integrals
over the half-space `⟪e, x⟫ > 0`. The measure can be any additive Haar measure. -/
theorem ContDiff.hardy_inner_sq_openHalfSpace_le (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    ‖e‖ ^ 2 / 4 * ∫ x in openHalfSpace e, u x ^ 2 / ⟪e, x⟫_ℝ ^ 2 ∂μ ≤
      ∫ x in openHalfSpace e, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have := hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (μ := μ) hc h0
  rwa [← setLIntegral_ofReal_sq_div_inner_sq, ← ofReal_integral_eq_lintegral_ofReal
    (hu.integrableOn_sq_div_inner_sq hc h0)
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)] at this

/-! ### Functions not vanishing on the hyperplane -/

namespace TauCeti

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the point `y` of the hyperplane `⟪e, y⟫ = 0` lies in the ball of radius `r / 2` about `x₀`,
then `⟪e, x⟫⁻²`, restricted to the half-space and to the ball of radius `r`, has infinite integral
along the line through `y` in the direction `e`. -/
private theorem lintegral_line_indicator_inv_enorm_inner_sq (he : ‖e‖ = 1) {x₀ y : E} {r : ℝ}
    (hr : 0 < r) (hy₀ : ⟪e, y⟫_ℝ = 0) (hy : y ∈ Metric.ball x₀ (r / 2)) :
    ∫⁻ t : ℝ, ((openHalfSpace e : Set E) ∩ Metric.ball x₀ r).indicator
      (fun x ↦ ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2) (y + t • e) = ∞ := by
  rw [eq_top_iff, ← lintegral_Ioo_inv_enorm_pow_eq_top one_le_two (half_pos hr),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ Ioo 0 (r / 2)
  swap
  · simp [indicator_of_notMem ht]
  have hval : ⟪e, y + t • e⟫_ℝ = t := by
    rw [inner_add_right, hy₀, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hmem : y + t • e ∈ (openHalfSpace e : Set E) ∩ Metric.ball x₀ r := by
    refine ⟨mem_openHalfSpace.2 (hval.symm ▸ ht.1), ?_⟩
    have h1 : ‖t • e‖ < r / 2 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have h2 : ‖y - x₀‖ < r / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (y - x₀) (t • e)]
  rw [indicator_of_mem ht, indicator_of_mem hmem, hval]

/-- `⟪e, x⟫⁻²` has infinite integral over the part of a ball about a point of the hyperplane
`⟪e, x⟫ = 0` where `⟪e, x⟫ > 0`. -/
private theorem setLIntegral_halfSpace_inter_ball_inv_enorm_inner_sq (he : ‖e‖ = 1) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in (openHalfSpace e : Set E) ∩ Metric.ball x₀ r, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 ∂μ = ∞ := by
  have hS : MeasurableSet ((openHalfSpace e : Set E) ∩ Metric.ball x₀ r) :=
    (measurableSet_openHalfSpace e).inter measurableSet_ball
  have hgm : Measurable (((openHalfSpace e : Set E) ∩ Metric.ball x₀ r).indicator
      fun x ↦ ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2) :=
    ((continuous_const.inner continuous_id).measurable.eNorm.inv.pow_const 2).indicator hS
  -- The line integrals in the direction `e` are infinite near `x₀` in the hyperplane.
  have hvol : ∫⁻ x in (openHalfSpace e : Set E) ∩ Metric.ball x₀ r, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 = ∞ := by
    rw [← lintegral_indicator hS, lintegral_eq_lintegral_lintegral_line e he hgm.aemeasurable,
      eq_top_iff]
    set B : Set (ℝ ∙ e)ᗮ := Subtype.val ⁻¹' Metric.ball x₀ (r / 2)
    have hB : IsOpen B := Metric.isOpen_ball.preimage continuous_subtypeVal
    have hBne : B.Nonempty := ⟨⟨x₀, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx₀⟩,
      Metric.mem_ball_self (half_pos hr)⟩
    calc ∞ = ∫⁻ _ in B, ∞ := by
          rw [setLIntegral_const, ENNReal.top_mul (hB.measure_pos volume hBne).ne']
      _ = ∫⁻ y in B, ∫⁻ t : ℝ, ((openHalfSpace e : Set E) ∩ Metric.ball x₀ r).indicator
            (fun x ↦ ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2) ((y : E) + t • e) :=
          setLIntegral_congr_fun hB.measurableSet fun y hy ↦
            (lintegral_line_indicator_inv_enorm_inner_sq he hr
              (Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property) hy).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.restrict_smul, lintegral_smul_measure,
    hvol, ENNReal.smul_top,
    ite_eq_right (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne']

/-- The case `‖e‖ = 1` of `TauCeti.setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top`. -/
private theorem setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top_of_norm_eq_one (he : ‖e‖ = 1)
    {x₀ : E} (hx₀ : ⟪e, x₀⟫_ℝ = 0) (hu : ContinuousAt u x₀) (h0 : u x₀ ≠ 0) :
    ∫⁻ x in openHalfSpace e, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ = ∞ := by
  refine LowerSemicontinuousAt.lintegral_mul_eq_top (b := x₀)
    (ENNReal.continuous_ofReal.continuousAt.comp (hu.pow 2)).lowerSemicontinuousAt
    (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero h0)).ne' fun S hS ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine eq_top_mono (lintegral_mono_set hball) ?_
  rw [Measure.restrict_restrict measurableSet_ball, inter_comm]
  exact setLIntegral_halfSpace_inter_ball_inv_enorm_inner_sq he hx₀ hr

/-- **The inverse-square integral at a hyperplane is infinite.** Let `e ≠ 0`. If `u` is continuous
and not zero at a point of the hyperplane `⟪e, x⟫ = 0`, then `∫ u² / ⟪e, x⟫² = ∞` over the
half-space `⟪e, x⟫ > 0`. So `u` has to vanish on the hyperplane in
`ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le`. -/
theorem setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top (he : e ≠ 0) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) (hu : ContinuousAt u x₀) (h0 : u x₀ ≠ 0) :
    ∫⁻ x in openHalfSpace e, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ = ∞ := by
  have hn : 0 < ‖e‖⁻¹ := inv_pos.2 (norm_pos_iff.2 he)
  rw [← setLIntegral_ofReal_sq_div_inner_sq]
  simp only [sq_div_inner_sq_eq_normalize he]
  rw [← openHalfSpace_smul hn, setLIntegral_ofReal_sq_div_inner_sq (u := fun x ↦ ‖e‖⁻¹ * u x)]
  exact setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top_of_norm_eq_one (norm_smul_inv_norm he)
    (by rw [real_inner_smul_left, hx₀, mul_zero]) (hu.const_mul _) (mul_ne_zero hn.ne' h0)

end TauCeti
