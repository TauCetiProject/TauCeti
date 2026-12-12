/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Exact simple-function representatives

A strongly measurable function with finite range has an exact simple-function
representative for the same sigma-algebra. This lets finite-range adapted processes use
simple-function operations without changing their functions or measurable-space indices.
-/

public section

namespace MeasureTheory

/-- A strongly measurable function with finite range is represented exactly by a simple
function, using the same domain sigma-algebra. -/
theorem StronglyMeasurable.exists_simpleFunc_eq {α E : Type*}
    {m : MeasurableSpace α} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] {f : α → E}
    (hf : StronglyMeasurable[m] f) (hfinite : (Set.range f).Finite) :
    ∃ s : @SimpleFunc α m E, (s : α → E) = f :=
  ⟨⟨f, fun _ ↦ hf.measurableSet_eq_fun stronglyMeasurable_const, hfinite⟩, rfl⟩

end MeasureTheory
