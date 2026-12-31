/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measurable minorants preserving weighted integrals

For an s-finite measure, Mathlib's `MeasureTheory.exists_measurable_le_forall_setLIntegral_eq` gives
every `f : α → ℝ≥0∞` a measurable minorant with the same lower integral over every set. This file
adds a weight: one minorant preserves the integrals over all sets both of `f` and of `f w`, for a
given almost everywhere measurable and almost everywhere finite weight `w`
(`MeasureTheory.exists_measurable_le_forall_setLIntegral_eq_and_mul`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For an s-finite measure and an almost everywhere measurable and almost everywhere finite weight
`w`, every function `f : α → ℝ≥0∞` has a measurable minorant `g ≤ f` such that `g` has the same
lower integral as `f`, and `g w` the same as `f w`, over every set. -/
theorem exists_measurable_le_forall_setLIntegral_eq_and_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_top : ∀ᵐ x ∂μ, w x < ∞) (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ (∀ s, ∫⁻ x in s, f x ∂μ = ∫⁻ x in s, g x ∂μ) ∧
      ∀ s, ∫⁻ x in s, f x * w x ∂μ = ∫⁻ x in s, g x * w x ∂μ := by
  have hwd (h : α → ℝ≥0∞) (s : Set α) :
      ∫⁻ x in s, h x ∂μ.withDensity w = ∫⁻ x in s, h x * w x ∂μ := by
    rw [restrict_withDensity' s,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.restrict
        (ae_restrict_of_ae hw_top)]
    simp only [Pi.mul_apply, mul_comm]
  -- The maximum of a minorant for the first property and one for the second has both.
  obtain ⟨g₁, hg₁, hg₁f, h₁⟩ := exists_measurable_le_forall_setLIntegral_eq μ f
  obtain ⟨g₂, hg₂, hg₂f, h₂⟩ := exists_measurable_le_forall_setLIntegral_eq (μ.withDensity w) f
  simp only [hwd] at h₂
  have hle : g₁ ⊔ g₂ ≤ f := sup_le hg₁f hg₂f
  refine ⟨g₁ ⊔ g₂, hg₁.sup hg₂, hle, fun s ↦ le_antisymm ?_ (lintegral_mono hle),
    fun s ↦ le_antisymm ?_ ?_⟩
  · exact (h₁ s).trans_le (lintegral_mono (le_sup_left : g₁ ≤ g₁ ⊔ g₂))
  · rw [h₂]
    gcongr with x
    exact (le_sup_right : g₂ ≤ g₁ ⊔ g₂) x
  · gcongr with x
    exact hle x

end MeasureTheory
