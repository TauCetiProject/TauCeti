/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Integral bounds for Lipschitz images

For a `K`-Lipschitz map `φ` and functions `X`, `Y` on a measure space, this file bounds the second
moment and the mean of `φ ∘ X - φ ∘ Y` by the second moment of `X - Y`. Second moments are lower
Lebesgue integrals of squared extended norms, so no integrability hypothesis is needed.

For a finite measure supported on the nonnegative ray, the first moment controls the
Lipschitz constant of the integral of a dilated function.

## Main results

* `LipschitzWith.lintegral_eNorm_sub_sq_le`: `∫⁻ ‖φ X - φ Y‖ₑ² ≤ K² ∫⁻ ‖X - Y‖ₑ²`.
* `LipschitzWith.lintegral_eNorm_sub_sq_le_mul_sq`: if `∫⁻ ‖X - Y‖ₑ² ≤ r²`, then
  `∫⁻ ‖φ X - φ Y‖ₑ² ≤ (K r)²`.
* `LipschitzWith.lintegral_eNorm_sub_sq_le_of_le`: if `X` and `Y` approximate a common `S` with
  mean square errors at most `r²` and `s²`, then `∫⁻ ‖φ X - φ Y‖ₑ² ≤ (K (r + s))²`.
* `LipschitzWith.eNorm_integral_sub_le`: `‖∫ (φ X - φ Y)‖ₑ ≤ K r μ(univ)^(1/2)` if
  `∫⁻ ‖X - Y‖ₑ² ≤ r²`.
* `LipschitzWith.abs_integral_sub_le`, `LipschitzWith.integral_sub_sq_le`: the forms for a real
  function `φ` and real bounds, `|∫ (φ X - φ S)| ≤ K √a` on a probability space and
  `∫ (φ X - φ Y)² ≤ K² (√a + √b)²`.
* `LipschitzOnWith.integrable_of_ae_mem`: a function that is Lipschitz on a set of full measure is
  integrable for a finite measure with finite first moment.
* `LipschitzOnWith.norm_integral_comp_mul_sub_le`: for `f` Lipschitz on `[0, ∞)` and a measure on
  that ray, `‖∫ f (t x) - ∫ f (s x)‖ ≤ K (∫ x) |t - s|`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace LipschitzWith

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [SeminormedAddCommGroup E] {K : ℝ≥0}

section Seminormed

variable [SeminormedAddCommGroup F] {φ : E → F}

/-- A `K`-Lipschitz map contracts mean square distances by the factor `K²`:
`∫⁻ ‖φ X - φ Y‖ₑ² ≤ K² ∫⁻ ‖X - Y‖ₑ²`, for arbitrary functions `X` and `Y`. -/
theorem lintegral_eNorm_sub_sq_le (hφ : LipschitzWith K φ) (X Y : Ω → E) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ (K : ℝ≥0∞) ^ 2 * ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω ↦ ?_
  rw [← mul_pow, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
  exact pow_le_pow_left (hφ (X ω) (Y ω)) 2

/-- A `K`-Lipschitz map sends a mean square distance bound `∫⁻ ‖X - Y‖ₑ² ≤ r²` to
`∫⁻ ‖φ X - φ Y‖ₑ² ≤ (K r)²`, for arbitrary functions `X` and `Y`. -/
theorem lintegral_eNorm_sub_sq_le_mul_sq (hφ : LipschitzWith K φ) {X Y : Ω → E} {r : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ ((K : ℝ≥0∞) * r) ^ 2 := by
  rw [mul_pow]
  exact (hφ.lintegral_eNorm_sub_sq_le X Y).trans (mul_le_mul_right hr _)

/-- Coupled second moments of a Lipschitz image. If `X` and `Y` approximate a common `S` in mean
square, `∫⁻ ‖S - X‖ₑ² ≤ r²` and `∫⁻ ‖S - Y‖ₑ² ≤ s²`, then `∫⁻ ‖φ X - φ Y‖ₑ² ≤ (K (r + s))²` for a
`K`-Lipschitz map `φ`. Only the extended norm of the difference
`φ S - φ Y` needs to be almost everywhere measurable. -/
theorem lintegral_eNorm_sub_sq_le_of_le (hφ : LipschitzWith K φ) {S X Y : Ω → E}
    (hY : AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Y ω)‖ₑ) μ) {r s : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) (hs : ∫⁻ ω, ‖S ω - Y ω‖ₑ ^ 2 ∂μ ≤ s ^ 2) :
    ∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ ≤ ((K : ℝ≥0∞) * (r + s)) ^ 2 := by
  rw [mul_add]
  refine (lintegral_mono fun ω ↦ pow_le_pow_left ?_ 2).trans
    (TauCeti.lintegral_add_sq_le_of_le hY (hφ.lintegral_eNorm_sub_sq_le_mul_sq hr)
      (hφ.lintegral_eNorm_sub_sq_le_mul_sq hs))
  rw [← sub_sub_sub_cancel_left (φ (Y ω)) (φ (X ω)) (φ (S ω))]
  exact eNorm_sub_le.trans_eq (add_comm _ _)

end Seminormed

/-- The mean of the difference of two Lipschitz images: if `∫⁻ ‖X - Y‖ₑ² ≤ r²`, then
`‖∫ (φ X - φ Y)‖ₑ ≤ K r μ(univ)^(1/2)` for a `K`-Lipschitz map `φ`. No measurability is
assumed. -/
theorem eNorm_integral_sub_le [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    (hφ : LipschitzWith K φ) {X Y : Ω → E} {r : ℝ≥0∞}
    (hr : ∫⁻ ω, ‖X ω - Y ω‖ₑ ^ 2 ∂μ ≤ r ^ 2) :
    ‖∫ ω, (φ (X ω) - φ (Y ω)) ∂μ‖ₑ ≤ K * r * μ Set.univ ^ (2⁻¹ : ℝ) := by
  by_cases hg : AEStronglyMeasurable (fun ω ↦ φ (X ω) - φ (Y ω)) μ
  swap
  · rw [integral_non_aestronglyMeasurable hg, eNorm_zero]
    exact zero_le
  have h2 : (∫⁻ ω, ‖φ (X ω) - φ (Y ω)‖ₑ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) ≤ K * r := by
    rw [ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two]
    exact hφ.lintegral_eNorm_sub_sq_le_mul_sq hr
  -- Hölder's inequality for `‖φ X - φ Y‖ₑ * 1`.
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hg.eNorm
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul,
    one_div] at hH
  exact (eNorm_integral_le_lintegral_eNorm _).trans (hH.trans (mul_le_mul_left h2 _))

section Real

variable {φ : E → ℝ}

/-- The bias of a Lipschitz functional: on a probability space, if `∫⁻ ‖S - X‖ₑ² ≤ a`, then
`|∫ (φ X - φ S)| ≤ K √a` for a `K`-Lipschitz function `φ`. No measurability is assumed. -/
theorem abs_integral_sub_le [IsProbabilityMeasure μ] (hφ : LipschitzWith K φ) {S X : Ω → E}
    {a : ℝ} (ha : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal a) :
    |∫ ω, (φ (X ω) - φ (S ω)) ∂μ| ≤ K * √a := by
  have hle : ∫⁻ ω, ‖X ω - S ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal √a ^ 2 := by
    simp only [eNorm_sub_rev (X _)]
    exact ha.trans_eq (ENNReal.ofReal_sqrt_sq a).symm
  have hb := hφ.eNorm_integral_sub_le hle
  rw [measure_univ, ENNReal.one_rpow, mul_one, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg] at hb
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

/-- Coupled second moments of a Lipschitz functional: if `∫⁻ ‖S - X‖ₑ² ≤ a` and
`∫⁻ ‖S - Y‖ₑ² ≤ b`, then `∫ (φ X - φ Y)² ≤ K² (√a + √b)²` for a `K`-Lipschitz function `φ`, provided
`‖φ S - φ Y‖ₑ` is almost everywhere measurable. -/
theorem integral_sub_sq_le (hφ : LipschitzWith K φ) {S X Y : Ω → E}
    (hY : AEMeasurable (fun ω ↦ ‖φ (S ω) - φ (Y ω)‖ₑ) μ) {a b : ℝ}
    (ha : ∫⁻ ω, ‖S ω - X ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal a)
    (hb : ∫⁻ ω, ‖S ω - Y ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal b) :
    ∫ ω, (φ (X ω) - φ (Y ω)) ^ 2 ∂μ ≤ (K : ℝ) ^ 2 * (√a + √b) ^ 2 := by
  have hv := hφ.lintegral_eNorm_sub_sq_le_of_le hY (ha.trans_eq (ENNReal.ofReal_sqrt_sq a).symm)
    (hb.trans_eq (ENNReal.ofReal_sqrt_sq b).symm)
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
    ← ENNReal.ofReal_pow (by positivity)] at hv
  rw [← mul_pow]
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans ?_)
  refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (le_trans (le_of_eq ?_) hv)
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.eNorm_eq_ofReal_abs]

end Real

end LipschitzWith

namespace LipschitzOnWith

open Set

variable {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0}

/-- For a finite measure with finite first moment, a function that is Lipschitz on a set of full
measure is integrable. The set need not be measurable. -/
theorem integrable_of_ae_mem {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} {s : Set X}
    (hf : LipschitzOnWith K f s) (hμ : ∀ᵐ x ∂μ, x ∈ s) (hid : Integrable (fun x ↦ x) μ) :
    Integrable f μ := by
  by_cases h : μ = 0
  · simp [h]
  have : NeZero μ := ⟨h⟩
  obtain ⟨y, hy⟩ := hμ.exists
  have hmeas : AEStronglyMeasurable f μ := by
    obtain ⟨t, ht, hmem⟩ := hid.aestronglyMeasurable.isSeparable_ae_range
    obtain ⟨s', hs'μ, hs', hsub⟩ := hμ.exists_measurable_mem
    have hfull : ∀ᵐ x ∂μ, x ∈ s' ∩ closure t :=
      Filter.Eventually.and hs'μ (hmem.mono fun _ hx ↦ subset_closure hx)
    rw [← Measure.restrict_eq_self_of_ae_mem hfull]
    exact (hf.continuousOn.mono (inter_subset_left.trans hsub)).aestronglyMeasurable_of_isSeparable
      (hs'.inter isClosed_closure.measurableSet) (ht.closure.mono inter_subset_right)
  refine (((hid.sub (integrable_const y)).norm.const_mul (K : ℝ)).add
    (integrable_const ‖f y‖)).mono' hmeas ?_
  filter_upwards [hμ] with x hx
  exact (norm_le_norm_sub_add _ (f y)).trans (add_le_add_left (hf.norm_sub_le hx hy) _)

/-- The first moment bounds the Lipschitz constant of the integral of dilations of a
Lipschitz function on the nonnegative ray. -/
theorem norm_integral_comp_mul_sub_le [NormedSpace ℝ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → E} (hf : LipschitzOnWith K f (Ici 0))
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hid : Integrable (fun x ↦ x) μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖(∫ x, f (t * x) ∂μ) - ∫ x, f (s * x) ∂μ‖ ≤ K * (∫ x, x ∂μ) * |t - s| := by
  have hint (u : ℝ) (hu : 0 ≤ u) : Integrable (fun x ↦ f (u * x)) μ := by
    have huLip := (u • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.lipschitzOnWith (s := Ici 0)
    exact (hf.comp huLip fun _ hx ↦ mul_nonneg hu hx).integrable_of_ae_mem
      hμ hid
  rw [← integral_sub (hint t ht) (hint s hs)]
  calc
    _ ≤ ∫ x, K * |t - s| * x ∂μ := by
      refine norm_integral_le_of_norm_le (hid.const_mul _) ?_
      filter_upwards [hμ] with x hx
      have h := hf.norm_sub_le (mul_nonneg ht hx) (mul_nonneg hs hx)
      rwa [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hx, ← mul_assoc] at h
    _ = _ := by rw [integral_const_mul, mul_right_comm]

end LipschitzOnWith
