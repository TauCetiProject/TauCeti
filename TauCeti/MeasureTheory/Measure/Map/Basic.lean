/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map

/-! # The mass of a pushforward measure -/

public section

open Set

namespace MeasureTheory.Measure

/-- An almost everywhere measurable map preserves the total mass of a measure under pushforward. -/
theorem map_apply_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) : μ.map f univ = μ univ := by
  rw [map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ]

end MeasureTheory.Measure
