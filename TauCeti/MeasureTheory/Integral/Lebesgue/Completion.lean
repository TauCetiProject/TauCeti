/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower integrals and completion of a measure

Completing a measure enlarges the σ-algebra to the null-measurable sets, so more simple functions
compete in the supremum defining a lower Lebesgue integral. The integral is nevertheless unchanged,
for every function, measurable or not: a null-measurable function with values in `[0, ∞]` is almost
everywhere equal to a measurable one.

This turns statements about lower integrals of functions of a null-measurable map into statements
about a measurable map on the completed space.

## Main statements

* `MeasureTheory.lintegral_completion`: `∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ` for every `f`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Completing the measure does not change the lower integral of a null-measurable function. -/
private theorem lintegral_completion_of_nullMeasurable {f : α → ℝ≥0∞} (hf : NullMeasurable f μ) :
    ∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  have hle : ‹MeasurableSpace α› ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace α μ)) :=
    fun _ hs ↦ MeasurableSet.nullMeasurableSet hs
  have htrim : μ.completion.trim hle = μ :=
    @Measure.ext α _ _ _ fun s hs ↦ trim_measurableSet_eq hle hs
  have hae : f =ᵐ[μ] hf.aemeasurable.mk f := hf.aemeasurable.ae_eq_mk
  calc ∫⁻ x, f x ∂μ.completion = ∫⁻ x, hf.aemeasurable.mk f x ∂μ.completion :=
        lintegral_congr_ae hae
    _ = ∫⁻ x, hf.aemeasurable.mk f x ∂μ.completion.trim hle :=
        (lintegral_trim hle hf.aemeasurable.measurable_mk).symm
    _ = ∫⁻ x, f x ∂μ := by rw [htrim]; exact (lintegral_congr_ae hae).symm

/-- Completing the measure does not change lower integrals. No measurability of `f` is needed. -/
theorem lintegral_completion (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  apply le_antisymm
  · obtain ⟨g, hg, hgf, hfg⟩ :=
      exists_measurable_le_lintegral_eq (α := NullMeasurableSpace α μ) (μ := μ.completion) f
    have hg' : NullMeasurable (α := α) g μ := fun _ hs ↦ hg hs
    rw [hfg, lintegral_completion_of_nullMeasurable hg']
    exact lintegral_mono hgf
  · obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (μ := μ) f
    rw [hfg, ← lintegral_completion_of_nullMeasurable hg.nullMeasurable]
    exact lintegral_mono hgf

end MeasureTheory
