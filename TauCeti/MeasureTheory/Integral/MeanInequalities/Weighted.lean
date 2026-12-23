/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
-- `Mathlib.MeasureTheory.Function.SpecialFunctions.Basic` is imported privately: it supplies
-- the `MeasurablePow ℝ≥0∞ ℝ` instance used by `AEMeasurable.pow_const` in the proof.
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weighted Hölder inequality for a single function

For `1 < p`, an a.e. measurable weight `w` and every `f : α → ℝ≥0∞`,
`(∫⁻ f) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ w ^ (-(p - 1)⁻¹)) ^ (p - 1)`
(`AEMeasurable.rpow_lintegral_le_weighted`). No measurability of `f` is assumed: the proof
replaces `f` by a measurable minorant with the same lower integral and applies Hölder's
inequality to the splitting `f = (f w ^ (1 / p)) w ^ (-1 / p)`.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- **Weighted Hölder inequality for a single function.** For `1 < p`, an a.e. measurable weight
`w` and every `f`,
`(∫⁻ f) ^ p ≤ (∫⁻ f ^ p w) (∫⁻ w ^ (-(p - 1)⁻¹)) ^ (p - 1)`.
This is Hölder's inequality for the splitting `f = (f w ^ (1 / p)) w ^ (-1 / p)`. The weight must
be positive and finite only where `f` is nonzero, almost everywhere, and `f` need not be
measurable. -/
theorem _root_.AEMeasurable.rpow_lintegral_le_weighted {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw' : ∀ᵐ x ∂μ, f x ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, f x ∂μ) ^ p ≤
      (∫⁻ x, f x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hconj := Real.HolderConjugate.conjExponent hp
  -- A measurable minorant `g` of `f` with the same integral, split as `(g w^{1/p}) w^{-1/p}`.
  obtain ⟨g, hgm, hgf, hgeq⟩ := exists_measurable_le_lintegral_eq μ f
  have hsplit : ∀ᵐ x ∂μ, g x = g x * w x ^ p⁻¹ * w x ^ (-p⁻¹) := hw'.mono fun x hx ↦ by
    rcases eq_or_ne (g x) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨hx0, hxtop⟩ := hx fun hf ↦ h0 (nonpos_iff_eq_zero.1 (hf ▸ hgf x))
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hx0 hxtop, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have h1 (x : α) : (g x * w x ^ p⁻¹) ^ p = g x ^ p * w x := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']
  have h2 (x : α) : (w x ^ (-p⁻¹)) ^ p.conjExponent = w x ^ (-(p - 1)⁻¹) := by
    rw [← ENNReal.rpow_mul, neg_mul, ← div_eq_inv_mul, ← inv_div, hconj.div_conj_eq_sub_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (f := fun x ↦ g x * w x ^ p⁻¹) (g := fun x ↦ w x ^ (-p⁻¹))
    (hgm.aemeasurable.mul (hw.pow_const p⁻¹)) (hw.pow_const (-p⁻¹))
  simp only [Pi.mul_apply, h1, h2, ← lintegral_congr_ae hsplit] at hH
  calc (∫⁻ x, f x ∂μ) ^ p
      ≤ ((∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) *
          (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (1 / p.conjExponent)) ^ p := by
        rw [hgeq]
        exact ENNReal.rpow_le_rpow hH hp0.le
    _ = (∫⁻ x, g x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne',
          ← ENNReal.rpow_mul, one_div_mul_eq_div, hconj.div_conj_eq_sub_one]
    _ ≤ (∫⁻ x, f x ^ p * w x ∂μ) * (∫⁻ x, w x ^ (-(p - 1)⁻¹) ∂μ) ^ (p - 1) := by
        gcongr with x
        exact hgf x
