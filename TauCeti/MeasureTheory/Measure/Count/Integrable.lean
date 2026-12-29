/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Integrability for the counting measure

A function supported at one point is integrable for the counting measure
(`MeasureTheory.integrable_indicator_singleton_count`).
-/

public section

namespace MeasureTheory

/-- The restriction of any function to a point, extended by zero, is integrable for the counting
measure. -/
theorem integrable_indicator_singleton_count {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (a : α) (f : α → E) :
    Integrable (({a} : Set α).indicator f) Measure.count :=
  (integrableOn_singleton (by finiteness) (by simp)).integrable_indicator
    (measurableSet_singleton a)

end MeasureTheory
