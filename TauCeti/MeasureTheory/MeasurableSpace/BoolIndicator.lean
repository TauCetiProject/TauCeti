/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Data.Set.BoolIndicator

/-!
# Measurability of Boolean indicators

The Boolean indicator of a measurable set is measurable, written as `Set.boolIndicator` or as
`x ↦ decide (x ∈ s)`.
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

/-- The indicator `x ↦ decide (x ∈ s)` of a measurable set `s` is measurable. -/
theorem MeasurableSet.measurable_decide_mem {s : Set X} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) : Measurable fun x ↦ decide (x ∈ s) :=
  measurable_to_bool (by simpa [preimage] using hs)
