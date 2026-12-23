/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Essential suprema and changes of variables

If a measurable embedding `e` pushes a measure `μ` forward to a nonzero multiple of a measure `ν`,
then the essential supremum of `f ∘ e` for `μ` is the essential supremum of `f` for `ν`
(`MeasurableEmbedding.essSup_comp_eq_of_map_eq_smul`). For example, a similarity of a Euclidean
space multiplies Lebesgue measure by a nonzero factor, so it does not change essential suprema.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- An essential supremum is unchanged by a change of variables that carries one measure to a
nonzero multiple of the other. -/
theorem MeasurableEmbedding.essSup_comp_eq_of_map_eq_smul {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [CompleteLattice γ] {μ : Measure α} {ν : Measure β} {e : α → β}
    (he : MeasurableEmbedding e) {c : ℝ≥0∞} (hc : c ≠ 0) (h : μ.map e = c • ν) (f : β → γ) :
    essSup (fun x ↦ f (e x)) μ = essSup f ν := by
  simpa [h, hc, Function.comp_def] using (he.essSup_map_measure (μ := μ) (g := f)).symm
