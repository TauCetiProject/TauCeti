/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Analysis.Convolution.Young

/-!
# `Lᵖ` bounds for interval integrals

Two `Lᵖ` bounds for functions defined by oriented interval integrals, the form in which time
integrals appear in Duhamel formulas and spatial averages appear in d'Alembert's formula.

* `TauCeti.eLpNorm_intervalIntegral_le_lintegral_eLpNorm`: Minkowski's integral inequality
  (`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`) for interval integrals. For `1 ≤ p ≤ ∞`, the
  `Lᵖ` seminorm of `x ↦ ∫_a^b F(x, s) ds` is at most `∫_{Ι a b} ‖F(·, s)‖_p ds`, whatever the
  order of `a` and `b`.
* `TauCeti.eLpNorm_intervalIntegral_sub_add_le`: the integral of `g` over the window
  `[x - τ, x + τ]` has `Lᵖ` norm at most `2 |τ| ‖g‖_p` on the real line, for every `1 ≤ p ≤ ∞`,
  by Young's inequality (`MeasureTheory.eLpNorm_lintegral_convolution_le`) for the convolution
  of `g` with the indicator of the window. It is the `Lᵖ` bound behind `D⁻¹ sin(τD)` in
  d'Alembert's formula.
-/

public section

namespace TauCeti

open MeasureTheory Set Function
open scoped ENNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Minkowski's integral inequality for interval integrals.** For `1 ≤ p ≤ ∞`, the `Lᵖ(μ)`
seminorm of `x ↦ ∫_a^b F(x, s) ds` is at most the integral over the unordered interval `Ι a b` of
the `Lᵖ(μ)` seminorms of the functions `x ↦ F(x, s)`. -/
theorem eLpNorm_intervalIntegral_le_lintegral_eLpNorm {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] [SFinite μ] {F : α → ℝ → E}
    {a b : ℝ} (hF : AEStronglyMeasurable (uncurry F) (μ.prod (volume.restrict (Ι a b))))
    (hc : ∀ s, Continuous fun x ↦ F x s) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ s in a..b, F x s) p μ ≤ ∫⁻ s in Ι a b, eLpNorm (fun x ↦ F x s) p μ := by
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  calc eLpNorm (fun x ↦ (if a ≤ b then 1 else -1 : ℝ) • ∫ s in Ι a b, F x s) p μ
      = ‖(if a ≤ b then 1 else -1 : ℝ)‖ₑ * eLpNorm (fun x ↦ ∫ s in Ι a b, F x s) p μ :=
        eLpNorm_const_smul _ (fun x ↦ ∫ s in Ι a b, F x s) p μ
    _ = eLpNorm (fun x ↦ ∫ s in Ι a b, F x s) p μ := by split_ifs <;> simp
    _ ≤ _ := eLpNorm_integral_le_lintegral_eLpNorm (by simp [Measure.support_eq_univ]) hF hc hp

/-- **The `Lᵖ` bound for integrals over a moving window.** For `1 ≤ p ≤ ∞` and every `τ`, the
function `x ↦ ∫_{x - τ}^{x + τ} g` on the real line has `Lᵖ` norm at most `2 |τ| ‖g‖_p`. The
constant is the length of the window. -/
theorem eLpNorm_intervalIntegral_sub_add_le {g : ℝ → E} (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (τ : ℝ) :
    eLpNorm (fun x ↦ ∫ y in x - τ..x + τ, g y) p volume ≤
      ENNReal.ofReal (2 * |τ|) * eLpNorm g p volume := by
  -- The window integral is dominated by the convolution of `‖g‖` with the indicator `χ` of the
  -- window, and Young's inequality bounds that convolution.
  have hΙ : MeasurableSet (Ι (-τ) τ) := measurableSet_uIoc
  set χ : ℝ → ℝ := (Ι (-τ) τ).indicator fun _ ↦ 1
  have hχ : AEStronglyMeasurable χ volume := aestronglyMeasurable_const.indicator hΙ
  have hpt (x : ℝ) : ‖∫ y in x - τ..x + τ, g y‖ₑ ≤ ‖∫⁻ t, ‖χ t‖ₑ * ‖g (x - t)‖ₑ‖ₑ := by
    rw [eNorm_eq_self]
    have hn : ‖∫ y in x - τ..x + τ, g y‖ = ‖∫ t in Ι (-τ) τ, g (x - t)‖ := by
      rw [← intervalIntegral.norm_integral_eq_norm_integral_uIoc,
        intervalIntegral.integral_comp_sub_left (fun y ↦ g y), sub_neg_eq_add]
    calc ‖∫ y in x - τ..x + τ, g y‖ₑ = ‖∫ t in Ι (-τ) τ, g (x - t)‖ₑ := by
          rw [← ofReal_norm, hn, ofReal_norm]
      _ ≤ ∫⁻ t in Ι (-τ) τ, ‖g (x - t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t, (Ι (-τ) τ).indicator (fun t ↦ ‖g (x - t)‖ₑ) t :=
          (lintegral_indicator hΙ _).symm
      _ ≤ ∫⁻ t, ‖χ t‖ₑ * ‖g (x - t)‖ₑ := lintegral_mono fun t ↦ by
          by_cases ht : t ∈ Ι (-τ) τ <;> simp [χ, ht]
  have hvol : eLpNorm χ 1 volume = ENNReal.ofReal (2 * |τ|) := by
    rw [eLpNorm_indicator_const hΙ.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
      Real.volume_uIoc, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    simp
  -- The window integral is measurable: up to sign, it integrates the jointly measurable
  -- `(x, s) ↦ g' (x + s)` over `s ∈ Ι (-τ) τ`, for the strongly measurable representative
  -- `g' = hg.mk g` of `g`.
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y in x - τ..x + τ, g y) volume := by
    have hwin : (fun x ↦ ∫ y in x - τ..x + τ, g y) =
        fun x ↦ (if -τ ≤ τ then 1 else -1 : ℝ) • ∫ s in Ι (-τ) τ, hg.mk g (x + s) := by
      ext x
      rw [intervalIntegral.integral_congr_ae (hg.ae_eq_mk.mono fun _ h _ ↦ h),
        ← intervalIntegral.intervalIntegral_eq_integral_uIoc,
        intervalIntegral.integral_comp_add_left (fun y ↦ hg.mk g y), sub_eq_add_neg]
    rw [hwin]
    exact ((hg.stronglyMeasurable_mk.comp_measurable measurable_add).aestronglyMeasurable
      (μ := volume.prod (volume.restrict (Ι (-τ) τ)))).integral_prod_right'.const_smul _
  have hmono := eLpNorm_mono_eNorm (p := p) hm hpt
  exact hmono.trans ((eLpNorm_lintegral_convolution_le hχ hg hp).trans_eq (by rw [hvol]))

end TauCeti
