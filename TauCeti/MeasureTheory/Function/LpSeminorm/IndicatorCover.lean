/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Subadditivity of `eLpNorm` over the indicators of a finite cover

For `1 ≤ p`, if almost every point lies in one of finitely many null-measurable sets `t i`, the
`Lᵖ` seminorm of `f` is at most the sum of the `Lᵖ` seminorms of the indicators `(t i).indicator f`
(`MeasureTheory.eLpNorm_le_sum_eLpNorm_indicator_of_ae_mem_iUnion`). This is the indicator form of
`MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`: estimates proved separately on the
pieces of a cover of the whole space, such as the compact core and the ends of a punctured
surface, add up to an estimate of `f`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α ε ι : Type*} {m : MeasurableSpace α} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ : Measure α}

/-- **Subadditivity of `eLpNorm` over the indicators of a finite cover.** For `1 ≤ p`, if almost
every point lies in one of finitely many null-measurable sets `t i`, the `Lᵖ` seminorm of `f` is at
most the sum of the `Lᵖ` seminorms of the indicators `(t i).indicator f`. -/
theorem eLpNorm_le_sum_eLpNorm_indicator_of_ae_mem_iUnion [Fintype ι] (f : α → ε) (hp : 1 ≤ p)
    {t : ι → Set α} (ht : ∀ i, NullMeasurableSet (t i) μ) (h : ∀ᵐ x ∂μ, x ∈ ⋃ i, t i) :
    eLpNorm f p μ ≤ ∑ i, eLpNorm ((t i).indicator f) p μ := by
  calc eLpNorm f p μ = eLpNorm f p (μ.restrict (⋃ i, t i)) := by
        rw [Measure.restrict_eq_self_of_ae_mem h]
    _ ≤ ∑ i, eLpNorm f p (μ.restrict (t i)) :=
        eLpNorm_restrict_le_sum_of_subset_iUnion f hp subset_rfl
    _ = ∑ i, eLpNorm ((t i).indicator f) p μ := by
        simp only [eLpNorm_indicator_eq_eLpNorm_restrict (ht _)]

end MeasureTheory
