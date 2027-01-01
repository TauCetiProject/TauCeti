/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Compact inner approximation of null measurable sets

Mathlib's `MeasurableSet.exists_isCompact_isClosed_lt_add` approximates a measurable set of finite
measure from inside by compact closed sets. This file extends it to null measurable sets
(`MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_lt_add`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {μ : Measure α}

/-- If `μ` is inner regular for finite measure sets with respect to compact sets, then every null
measurable set of finite measure is approximated from inside by a compact closed set. -/
theorem NullMeasurableSet.exists_isCompact_isClosed_lt_add [BorelSpace α] [R1Space α]
    [μ.InnerRegularCompactLTTop] {s : Set α} (hs : NullMeasurableSet s μ) (hs' : μ s ≠ ∞)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ s, IsCompact K ∧ IsClosed K ∧ μ s < μ K + ε := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨K, hKt, hK, hKcl, hμ⟩ :=
    ht.exists_isCompact_isClosed_lt_add (measure_ne_top_of_subset hts hs') hε
  exact ⟨K, hKt.trans hts, hK, hKcl, by rwa [← measure_congr hst]⟩

end MeasureTheory
