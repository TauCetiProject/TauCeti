/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.FDeriv.Indicator
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Hardy's inequality for the distance to a hyperplane

Let `e` be a unit vector of a Euclidean space `E` and `H = {x | ⟪e, x⟫ > 0}`. Every compactly
supported real `C¹` function `u` on `E` that vanishes on the hyperplane `⟪e, x⟫ = 0` satisfies
`¼ ∫_H u² / ⟪e, x⟫² ≤ ∫_H ‖Du‖²`. On `H`, `⟪e, x⟫` is the distance to the hyperplane. The values of
`u` on the hyperplane matter: if `u` is not zero at one of its points, the left side is infinite.

For the proof, `u²` cut off along `H` is still `C¹`, since `u²` and its derivative vanish on the
hyperplane. Integrating its derivative along the field `F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e`, `δ > 0`, by
parts, and using `div F - ‖F‖² = ¼ (⟪e, x⟫ + δ)⁻²`, gives the inequality with the weight
`(⟪e, x⟫ + δ)⁻²`. Then `δ` tends to `0`.

## Main results

* `ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le`: the inequality for integrals
  with values in `[0, ∞]`.
* `ContDiff.integrableOn_sq_div_inner_sq` and `ContDiff.hardy_inner_sq_halfSpace`: the weighted
  square is integrable, and the inequality for real integrals.
* `TauCeti.setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top`: the weighted integral is infinite when
  `u` is continuous and not zero at a point of the hyperplane.
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {e : E} {u : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_halfSpace (e : E) : MeasurableSet {x | 0 < ⟪e, x⟫_ℝ} :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
/-- The field `F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e` is `C¹` where `⟪e, x⟫ + δ ≠ 0`, and there
`div F = ½ (⟪e, x⟫ + δ)⁻²`. -/
private theorem contDiffAt_trace_hyperplaneField (he : ‖e‖ = 1) {δ : ℝ} {x : E}
    (hx : ⟪e, x⟫_ℝ + δ ≠ 0) :
    ContDiffAt ℝ 1 (fun y : E ↦ (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x ∧
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y : E ↦ (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x : E →ₗ[ℝ] E) =
        1 / 2 * ((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ := by
  have hx0 : innerSL ℝ e x + δ ≠ 0 := hx
  refine ⟨(contDiffAt_const.mul (((innerSL ℝ e).contDiff.contDiffAt.add contDiffAt_const).inv
    hx0)).smul contDiffAt_const, ?_⟩
  have hA := ((hasDerivAt_inv hx0).comp_hasFDerivAt x
    ((innerSL ℝ e).hasFDerivAt.add_const δ)).const_mul (-(1 / 2))
  simp only [Function.comp_apply] at hA
  rw [trace_fderiv_smul_const hA.differentiableAt, hA.fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, he, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the `C¹` function `u` vanishes on the hyperplane `⟪e, x⟫ = 0`, then `u²` cut off along the
half-space is `C¹`, with derivative `2 u Du` on the half-space and `0` off it. -/
private theorem contDiff_fderiv_indicator_halfSpace_sq (hu : ContDiff ℝ 1 u)
    (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    ContDiff ℝ 1 ({x | 0 < ⟪e, x⟫_ℝ}.indicator fun x ↦ u x ^ 2) ∧
      ∀ x, fderiv ℝ ({x | 0 < ⟪e, x⟫_ℝ}.indicator fun x ↦ u x ^ 2) x =
        {x | 0 < ⟪e, x⟫_ℝ}.indicator (fun x ↦ (2 * u x) • fderiv ℝ u x) x := by
  have hu₂ : ContDiff ℝ 1 fun x ↦ u x ^ 2 := hu.pow 2
  have hd : (fderiv ℝ fun y ↦ u y ^ 2) = fun x ↦ (2 * u x) • fderiv ℝ u x := funext fun x ↦ by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hfr (x : E) (hx : x ∈ frontier {x | 0 < ⟪e, x⟫_ℝ}) : u x = 0 :=
    h0 x (frontier_lt_subset_eq continuous_const (continuous_const.inner continuous_id) hx).symm
  have h₀ (x : E) (hx : x ∈ frontier {x | 0 < ⟪e, x⟫_ℝ}) : u x ^ 2 = 0 := by
    rw [hfr x hx, zero_pow two_ne_zero]
  have h₁ (x : E) (hx : x ∈ frontier {x | 0 < ⟪e, x⟫_ℝ}) :
      fderiv ℝ (fun y ↦ u y ^ 2) x = 0 := by
    simp only [hd, hfr x hx, mul_zero, zero_smul]
  refine ⟨hu₂.indicator_of_fderiv_eq_zero h₀ h₁, fun x ↦ ?_⟩
  rw [((hu₂.differentiable one_ne_zero).hasFDerivAt_indicator h₀ h₁ x).fderiv, hd]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The integral of `div F` against a function `w` whose support avoids `⟪e, x⟫ + δ = 0`, for the
field `F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e`. -/
private theorem integral_trace_hyperplaneField_mul (he : ‖e‖ = 1) {δ : ℝ} {w : E → ℝ}
    (hw : ∀ x ∈ tsupport w, ⟪e, x⟫_ℝ + δ ≠ 0) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦
      (-(1 / 2) * (innerSL ℝ e y + δ)⁻¹) • e) x : E →ₗ[ℝ] E) * w x ∂μ =
        1 / 2 * ∫ x, ((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ • w x ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  by_cases hx : x ∈ tsupport w
  · rw [(contDiffAt_trace_hyperplaneField he (hw x hx)).2, mul_assoc, smul_eq_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, smul_zero, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound `-⟨F, D(u²)⟩ ≤ ‖Du‖² + ‖F‖² u²` on a set `H`, for the field
`F(x) = -½ (⟪e, x⟫ + δ)⁻¹ e`. -/
private theorem neg_smul_indicator_apply_le (he : ‖e‖ = 1) (H : Set E) (δ : ℝ) (x : E) :
    -((-(1 / 2) * (⟪e, x⟫_ℝ + δ)⁻¹) •
        H.indicator (fun x ↦ (2 * u x) • fderiv ℝ u x) x e) ≤
      H.indicator (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) x +
        1 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ • H.indicator (fun x ↦ u x ^ 2) x) := by
  by_cases hx : x ∈ H
  · have h1 : fderiv ℝ u x e ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      gcongr
      simpa [he] using (fderiv ℝ u x).le_opNorm e
    rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, ← inv_pow]
    simp only [smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (fderiv ℝ u x e - 1 / 2 * (⟪e, x⟫_ℝ + δ)⁻¹ * u x)]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx]
    simp

/-- Hardy's inequality on the half-space with the weight `(⟪e, x⟫ + δ)⁻²`, `δ > 0`. -/
private theorem hardy_inner_add_sq_halfSpace (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (he : ‖e‖ = 1) (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, ENNReal.ofReal (1 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2)) ∂μ ≤
      ENNReal.ofReal (∫ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  obtain ⟨hw, hdw⟩ := contDiff_fderiv_indicator_halfSpace_sq hu h0
  set H : Set E := {x | 0 < ⟪e, x⟫_ℝ}
  set w : E → ℝ := H.indicator fun x ↦ u x ^ 2 with hw_def
  have hHm : MeasurableSet H := measurableSet_halfSpace e
  have hcont : Continuous fun x : E ↦ ⟪e, x⟫_ℝ := continuous_const.inner continuous_id
  have hwc : HasCompactSupport w := hc.mono (support_indicator.trans_subset
    (inter_subset_right.trans fun x hx hx0 ↦ hx (by simp [hx0])))
  have hpos (x : E) (hx : x ∈ tsupport w) : 0 < ⟪e, x⟫_ℝ + δ :=
    add_pos_of_nonneg_of_pos (closure_lt_subset_le continuous_const hcont
      (closure_mono support_indicator_subset hx)) hδ
  have ha : ContinuousOn (fun x : E ↦ (⟪e, x⟫_ℝ + δ)⁻¹) (tsupport w) :=
    (hcont.add continuous_const).continuousOn.inv₀ fun x hx ↦ (hpos x hx).ne'
  -- Integration by parts of the derivative of `w` along the field.
  have hibp := integral_fderiv_apply_eq_neg_integral_trace_mul (μ := μ) hw hwc
    fun x hx ↦ (contDiffAt_trace_hyperplaneField he (hpos x hx).ne').1
  simp only [map_smul] at hibp
  have hi₁ : Integrable (fun x ↦ (-(1 / 2) * (⟪e, x⟫_ℝ + δ)⁻¹) • fderiv ℝ w x e) μ :=
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_smul_of_continuousOn
      (hwc.fderiv_apply ℝ e) (tsupport_fderiv_apply_subset ℝ e)
      (continuousOn_const.mul ha)
  have hi₂ : Integrable (fun x ↦ ((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ • w x) μ :=
    hw.continuous.integrable_smul_of_continuousOn hwc subset_rfl
      ((ha.pow 2).congr fun x _ ↦ (inv_pow _ _).symm)
  have hi₃ : Integrable (H.indicator fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    ((hu.continuous_fderiv one_ne_zero).integrable_norm_sq_of_hasCompactSupport
      (hc.fderiv ℝ)).indicator hHm
  rw [integral_trace_hyperplaneField_mul he fun x hx ↦ (hpos x hx).ne'] at hibp
  simp only [innerSL_apply_apply] at hibp
  have hmono := integral_mono hi₁.neg (hi₃.add (hi₂.const_mul (1 / 4))) fun x ↦ by
    simpa only [Pi.neg_apply, Pi.add_apply, hdw] using neg_smul_indicator_apply_le he H δ x
  simp only [Pi.neg_apply, Pi.add_apply] at hmono
  rw [integral_neg, integral_add hi₃ (hi₂.const_mul _), integral_const_mul,
    integral_indicator hHm] at hmono
  have hL (x : E) (hx : x ∈ H) : 1 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ • w x) =
      1 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2) := by
    rw [hw_def, indicator_of_mem hx, smul_eq_mul]
  have hLi : IntegrableOn (fun x ↦ 1 / 4 * (((⟪e, x⟫_ℝ + δ) ^ 2)⁻¹ * u x ^ 2)) H μ :=
    (hi₂.const_mul (1 / 4)).integrableOn.congr_fun hL hHm
  rw [← ofReal_integral_eq_lintegral_ofReal hLi (.of_forall fun x ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← setIntegral_congr_fun hHm hL, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by rw [hw_def, indicator_of_notMem hx, smul_zero, mul_zero], integral_const_mul]
  linarith

/-- **Hardy's inequality on a half-space**, as an inequality in `[0, ∞]`. Let `e` be a unit vector
and `u` a compactly supported real `C¹` function vanishing on the hyperplane `⟪e, x⟫ = 0`. Then
`¼ ∫ u² / ⟪e, x⟫² ≤ ∫ ‖Du‖²` for the integrals over the half-space `⟪e, x⟫ > 0`. The measure can be
any additive Haar measure. -/
theorem ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (he : ‖e‖ = 1) (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    ENNReal.ofReal (1 / 4) *
        ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ ≤
      ENNReal.ofReal (∫ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  have hcont : Continuous fun x : E ↦ ⟪e, x⟫_ℝ := continuous_const.inner continuous_id
  let G (k : ℕ) (x : E) : ℝ := 1 / 4 * (((⟪e, x⟫_ℝ + 1 / ((k : ℝ) + 1)) ^ 2)⁻¹ * u x ^ 2)
  have hGm (k : ℕ) : Measurable (G k) :=
    (((hcont.measurable.add_const _).pow_const 2).inv.mul
      (hu.continuous.measurable.pow_const 2)).const_mul _
  -- Let `δ = 1 / (k + 1)` tend to `0`, by Fatou's lemma.
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_halfSpace e) fun x hx ↦ ?_).trans
    ((lintegral_liminf_le (u := atTop) fun k ↦ (hGm k).ennreal_ofReal).trans
      (liminf_le_of_le (by isBoundedDefault) fun a ha ↦ ?_))
  · have hx : 0 < ⟪e, x⟫_ℝ := hx
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal (G k x)) atTop
        (𝓝 (ENNReal.ofReal (1 / 4 * (((⟪e, x⟫_ℝ + 0) ^ 2)⁻¹ * u x ^ 2)))) :=
      ENNReal.tendsto_ofReal ((((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow
        2).inv₀ (by simpa using hx.ne')).mul_const _ |>.const_mul _)
    rw [hlim.liminf_eq, add_zero, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow hx.le, ENNReal.inv_pow, Real.eNorm_eq_ofReal hx.le]
  · obtain ⟨k, hk⟩ := ha.exists
    exact hk.trans (hardy_inner_add_sq_halfSpace hu hc he h0 (by positivity))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The two forms of the weighted integral over the half-space. -/
private theorem setLIntegral_ofReal_sq_div_inner_sq :
    ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, ENNReal.ofReal (u x ^ 2 / ⟪e, x⟫_ℝ ^ 2) ∂μ =
      ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ := by
  refine setLIntegral_congr_fun (measurableSet_halfSpace e) fun x hx ↦ ?_
  have hx : 0 < ⟪e, x⟫_ℝ := hx
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hx.le, ENNReal.inv_pow, Real.eNorm_eq_ofReal hx.le]

/-- If the compactly supported `C¹` function `u` vanishes on the hyperplane `⟪e, x⟫ = 0`, `e` a unit
vector, then `u² / ⟪e, x⟫²` is integrable over the half-space `⟪e, x⟫ > 0`. -/
theorem ContDiff.integrableOn_sq_div_inner_sq (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (he : ‖e‖ = 1) (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    IntegrableOn (fun x ↦ u x ^ 2 / ⟪e, x⟫_ℝ ^ 2) {x | 0 < ⟪e, x⟫_ℝ} μ := by
  refine (lintegral_ofReal_ne_top_iff_integrable (f := fun x ↦ u x ^ 2 / ⟪e, x⟫_ℝ ^ 2)
    ((hu.continuous.measurable.pow_const 2).div ((continuous_const.inner
      continuous_id).measurable.pow_const 2)).aestronglyMeasurable
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))).1 fun h ↦ ?_
  have := hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (μ := μ) hc he h0
  rw [← setLIntegral_ofReal_sq_div_inner_sq, h,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (by norm_num)).ne'] at this
  exact ENNReal.ofReal_ne_top (top_le_iff.1 this)

/-- **Hardy's inequality on a half-space.** Let `e` be a unit vector and `u` a compactly supported
real `C¹` function vanishing on the hyperplane `⟪e, x⟫ = 0`. Then `¼ ∫ u² / ⟪e, x⟫² ≤ ∫ ‖Du‖²` for
the integrals over the half-space `⟪e, x⟫ > 0`. The measure can be any additive Haar measure. -/
theorem ContDiff.hardy_inner_sq_halfSpace (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (he : ‖e‖ = 1) (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → u x = 0) :
    1 / 4 * ∫ x in {x | 0 < ⟪e, x⟫_ℝ}, u x ^ 2 / ⟪e, x⟫_ℝ ^ 2 ∂μ ≤
      ∫ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have := hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le (μ := μ) hc he h0
  rwa [← setLIntegral_ofReal_sq_div_inner_sq, ← ofReal_integral_eq_lintegral_ofReal
    (hu.integrableOn_sq_div_inner_sq hc he h0)
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)] at this

/-! ### Functions not vanishing on the hyperplane -/

namespace TauCeti

/-- `∫_0^c t⁻² dt = ∞`. -/
private theorem lintegral_Ioo_inv_enorm_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioo 0 c, (‖t‖ₑ⁻¹) ^ 2 = ∞ := by
  by_contra h
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioo 0 c) := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
      (lt_top_iff_ne_top.2 h)
    beta_reduce
    rw [Real.rpow_neg ht.1.le, Real.rpow_two, eNorm_inv (pow_ne_zero 2 ht.1.ne'), eNorm_pow,
      ENNReal.inv_pow]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).1 hint
  norm_num at this

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- If `u` is continuous and not zero at `x₀`, an integral of a weight `W` against `u²` is infinite
as soon as `W` has infinite integral over the part of the domain in every ball about `x₀`. -/
private theorem setLIntegral_mul_sq_eq_top {x₀ : E} {S : Set E}
    (hS : MeasurableSet S) {W : E → ℝ≥0∞} (hu : ContinuousAt u x₀) (h0 : u x₀ ≠ 0)
    (hW : ∀ r > 0, ∫⁻ x in S ∩ Metric.ball x₀ r, W x ∂μ = ∞) :
    ∫⁻ x in S, W x * ENNReal.ofReal (u x ^ 2) ∂μ = ∞ := by
  have hpos : 0 < u x₀ ^ 2 := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hu.pow 2).eventually (lt_mem_nhds (half_lt_self hpos)))
  rw [eq_top_iff]
  calc ∞ = (∫⁻ x in S ∩ Metric.ball x₀ r, W x ∂μ) * ENNReal.ofReal (u x₀ ^ 2 / 2) := by
        rw [hW r hr, ENNReal.top_mul (ENNReal.ofReal_pos.2 (half_pos hpos)).ne']
    _ = ∫⁻ x in S ∩ Metric.ball x₀ r, W x * ENNReal.ofReal (u x₀ ^ 2 / 2) ∂μ :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in S ∩ Metric.ball x₀ r, W x * ENNReal.ofReal (u x ^ 2) ∂μ :=
        setLIntegral_mono' (hS.inter measurableSet_ball) fun x hx ↦ by
          gcongr
          exact (hball x hx.2).le
    _ ≤ ∫⁻ x in S, W x * ENNReal.ofReal (u x ^ 2) ∂μ := lintegral_mono_set inter_subset_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The slab part of the averaging argument: if `x` lies in the ball of radius `r / 2` about `x₀`
and `-(r / 2) < ⟪e, x⟫ < 0`, the integral of `⟪e, ·⟫⁻²` along the segment from `x` to
`x + (r / 2) e`, restricted to the half-space and to the ball of radius `r`, is infinite. -/
private theorem lintegral_Ioo_indicator_inv_enorm_inner_sq (he : ‖e‖ = 1) {x₀ x : E} {r : ℝ}
    (hx : x ∈ Metric.ball x₀ (r / 2)) (hneg : ⟪e, x⟫_ℝ < 0) (hr : -(r / 2) < ⟪e, x⟫_ℝ) :
    ∫⁻ s in Ioo 0 (r / 2), ({x | 0 < ⟪e, x⟫_ℝ} ∩ Metric.ball x₀ r).indicator
      (fun x ↦ ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2) (x + s • e) = ∞ := by
  set a := ⟪e, x⟫_ℝ with ha
  rw [eq_top_iff, ← lintegral_Ioo_inv_enorm_sq (show 0 < r / 2 + a by linarith),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self _ a]
  refine lintegral_mono fun s ↦ ?_
  by_cases hs : s + a ∈ Ioo 0 (r / 2 + a)
  swap
  · simp [indicator_of_notMem hs]
  have hs' : s ∈ Ioo 0 (r / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hval : ⟪e, x + s • e⟫_ℝ = s + a := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hmem : x + s • e ∈ {x | 0 < ⟪e, x⟫_ℝ} ∩ Metric.ball x₀ r := by
    refine ⟨by rw [mem_ofPred_eq, hval]; exact hs.1, ?_⟩
    have h1 : ‖s • e‖ < r / 2 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hs'.1]
      exact hs'.2
    have h2 : ‖x - x₀‖ < r / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    linarith [norm_add_le (x - x₀) (s • e)]
  rw [indicator_of_mem hs, indicator_of_mem hs', indicator_of_mem hmem, hval]

/-- `⟪e, x⟫⁻²` has infinite integral over the part of a ball about a point of the hyperplane
`⟪e, x⟫ = 0` where `⟪e, x⟫ > 0`. -/
private theorem setLIntegral_halfSpace_inter_ball_inv_enorm_inner_sq (he : ‖e‖ = 1) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ} ∩ Metric.ball x₀ r, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 ∂μ = ∞ := by
  have hcont : Continuous fun x : E ↦ ⟪e, x⟫_ℝ := continuous_const.inner continuous_id
  have hS : MeasurableSet ({x | 0 < ⟪e, x⟫_ℝ} ∩ Metric.ball x₀ r) :=
    (isOpen_lt continuous_const hcont).measurableSet.inter measurableSet_ball
  set g : E → ℝ≥0∞ :=
    ({x | 0 < ⟪e, x⟫_ℝ} ∩ Metric.ball x₀ r).indicator fun x ↦ ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 with hg
  have hgm : Measurable g := (hcont.measurable.eNorm.inv.pow_const 2).indicator hS
  rw [← lintegral_indicator hS, ← hg]
  -- Average the integral over the translations `x ↦ x + s e`, `0 < s < r / 2`.
  have havg : ENNReal.ofReal (r / 2) * ∫⁻ x, g x ∂μ =
      ∫⁻ x, (∫⁻ s in Ioo 0 (r / 2), g (x + s • e)) ∂μ := by
    rw [lintegral_lintegral_swap]
    · simp only [lintegral_add_right_eq_self g, setLIntegral_const, Real.volume_Ioo, sub_zero,
        mul_comm]
    · exact (hgm.comp (measurable_fst.add (measurable_snd.smul_const e))).aemeasurable
  -- The inner integral is infinite for `x` in the nonempty open set `B`.
  set B : Set E := Metric.ball x₀ (r / 2) ∩ {x | ⟪e, x⟫_ℝ < 0} ∩ {x | -(r / 2) < ⟪e, x⟫_ℝ}
  have hBo : IsOpen B := (Metric.isOpen_ball.inter (isOpen_lt hcont continuous_const)).inter
    (isOpen_lt continuous_const hcont)
  have hBne : B.Nonempty := by
    have hval : ⟪e, x₀ - (r / 4) • e⟫_ℝ = -(r / 4) := by
      rw [inner_sub_right, hx₀, inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    refine ⟨x₀ - (r / 4) • e, ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · rw [mem_ofPred_eq, hval]
      linarith
    · rw [mem_ofPred_eq, hval]
      linarith
  have htop : ∫⁻ x, (∫⁻ s in Ioo 0 (r / 2), g (x + s • e)) ∂μ = ∞ := by
    rw [eq_top_iff]
    calc ∞ = ∫⁻ _ in B, ∞ ∂μ := by
          rw [setLIntegral_const, ENNReal.top_mul (hBo.measure_pos μ hBne).ne']
      _ = ∫⁻ x in B, (∫⁻ s in Ioo 0 (r / 2), g (x + s • e)) ∂μ :=
          setLIntegral_congr_fun hBo.measurableSet fun x hx ↦
            (lintegral_Ioo_indicator_inv_enorm_inner_sq he hx.1.1 hx.1.2 hx.2).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  by_contra h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h (havg.trans htop)

/-- **The inverse-square integral at a hyperplane is infinite.** Let `e` be a unit vector. If `u`
is continuous and not zero at a point of the hyperplane `⟪e, x⟫ = 0`, then `∫ u² / ⟪e, x⟫² = ∞` over
the half-space `⟪e, x⟫ > 0`. So `u` has to vanish on the hyperplane in
`ContDiff.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le`. -/
theorem setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top (he : ‖e‖ = 1) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) (hu : ContinuousAt u x₀) (h0 : u x₀ ≠ 0) :
    ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖⟪e, x⟫_ℝ‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (u x ^ 2) ∂μ = ∞ :=
  setLIntegral_mul_sq_eq_top
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet hu h0
    fun _ hr ↦ setLIntegral_halfSpace_inter_ball_inv_enorm_inner_sq he hx₀ hr

end TauCeti
