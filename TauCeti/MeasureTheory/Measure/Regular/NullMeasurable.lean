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
(`MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_lt_add`). In particular a null
measurable set of finite measure has a compact closed subset of at least half its measure
(`MeasureTheory.NullMeasurableSet.exists_isCompact_isClosed_measure_le_two_mul`).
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

/-- If `μ` is inner regular for finite measure sets with respect to compact sets, then every null
measurable set of finite measure has a compact closed subset of at least half its measure. -/
theorem NullMeasurableSet.exists_isCompact_isClosed_measure_le_two_mul [BorelSpace α] [R1Space α]
    [μ.InnerRegularCompactLTTop] {s : Set α} (hs : NullMeasurableSet s μ) (hs' : μ s ≠ ∞) :
    ∃ K ⊆ s, IsCompact K ∧ IsClosed K ∧ μ s ≤ 2 * μ K := by
  rcases eq_or_ne (μ s) 0 with hs₀ | hs₀
  · exact ⟨∅, Set.empty_subset s, isCompact_empty, isClosed_empty, by simp [hs₀]⟩
  obtain ⟨K, hKs, hK, hKcl, hμ⟩ :=
    hs.exists_isCompact_isClosed_lt_add hs' (ENNReal.half_pos hs₀).ne'
  refine ⟨K, hKs, hK, hKcl, ?_⟩
  have h : μ s / 2 ≤ μ K := by
    nth_rw 1 [← ENNReal.add_halves (μ s)] at hμ
    exact (lt_of_add_lt_add_right hμ).le
  calc μ s = 2 * (μ s / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * μ K := by gcongr

end MeasureTheory
