/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Measure.NullMeasurable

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

/-- Completing the measure does not change lower integrals. No measurability of `f` is needed. -/
@[simp]
theorem lintegral_completion (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  apply le_antisymm
  · obtain ⟨g, hg, hgf, hfg⟩ :=
      exists_measurable_le_lintegral_eq (α := NullMeasurableSpace α μ) (μ := μ.completion) f
    -- Measurability on the completed space `NullMeasurableSpace α μ` unfolds to `NullMeasurable`.
    have hg' : NullMeasurable (α := α) g μ := hg
    calc ∫⁻ x, f x ∂μ.completion = ∫⁻ x, g x ∂μ.completion := hfg
      _ = ∫⁻ x, g x ∂μ := MeasurePreserving.lintegral_comp' (α := NullMeasurableSpace α μ)
        μ.measurePreserving_id_completion hg'.aemeasurable
      _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono hgf
  · obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (μ := μ) f
    calc ∫⁻ x, f x ∂μ = ∫⁻ x, g x ∂μ := hfg
      _ = ∫⁻ x, g x ∂μ.completion := (MeasurePreserving.lintegral_comp
        (α := NullMeasurableSpace α μ) μ.measurePreserving_id_completion hg).symm
      _ ≤ ∫⁻ x, f x ∂μ.completion := lintegral_mono hgf

end MeasureTheory
