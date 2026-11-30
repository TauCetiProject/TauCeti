/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.AddContent

/-!
# Vector measures from additive set functions dominated by a finite measure

Mathlib's `MeasureTheory.VectorMeasure.of_additive_of_le_measure` builds a vector measure from a
finitely additive set function dominated by a finite measure. This file records that the
resulting vector measure, coerced to a set function, is the set function it is built from.

## Main declarations

* `MeasureTheory.VectorMeasure.coe_of_additive_of_le_measure`: the coercion of
  `of_additive_of_le_measure f …` is `f`.
-/

public section

namespace MeasureTheory.VectorMeasure

/-- The vector measure `VectorMeasure.of_additive_of_le_measure f hf h'f h''f` is the set
function `f` it is built from. -/
@[simp]
theorem coe_of_additive_of_le_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] (f : Set α → E) (hf : ∀ s, ‖f s‖ₑ ≤ μ s)
    (h'f : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (h''f : ∀ s, ¬MeasurableSet s → f s = 0) :
    ⇑(of_additive_of_le_measure f hf h'f h''f) = f := by
  unfold of_additive_of_le_measure
  exact coe_mk _ _ _ _

end MeasureTheory.VectorMeasure
