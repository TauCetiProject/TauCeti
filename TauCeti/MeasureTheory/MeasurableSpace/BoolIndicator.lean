/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import TauCeti.Data.Set.BoolIndicator

/-!
# Measurability of Boolean indicators
-/

public section

open Set

variable {X : Type*} [MeasurableSpace X]

/-- The Boolean indicator of a measurable set is measurable. -/
theorem MeasurableSet.measurable_boolIndicator {s : Set X} (hs : MeasurableSet s) :
    Measurable s.boolIndicator := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · rw [preimage_boolIndicator_false]
    exact hs.compl
  · rw [preimage_boolIndicator_true]
    exact hs

namespace MeasureTheory

/-- The Boolean indicator of a null-measurable set is a.e. measurable. -/
theorem NullMeasurableSet.aemeasurable_boolIndicator {μ : Measure X} {s : Set X}
    (hs : NullMeasurableSet s μ) : AEMeasurable s.boolIndicator μ :=
  ((measurableSet_toMeasurable μ s).measurable_boolIndicator.aemeasurable).congr <|
    hs.toMeasurable_ae_eq.mem_iff.mono fun x hx ↦ by
      rw [Bool.eq_iff_iff, ← mem_iff_boolIndicator, ← mem_iff_boolIndicator]
      exact hx

end MeasureTheory
