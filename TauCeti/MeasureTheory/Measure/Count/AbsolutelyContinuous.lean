/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Absolute continuity with respect to counting measure

If singletons are measurable, counting measure gives mass one to every point, so every measure is
absolutely continuous with respect to it (`MeasureTheory.Measure.absolutelyContinuous_count`). No
finiteness or countability assumption is needed.
-/

public section

namespace MeasureTheory.Measure

/-- Every measure on a space with measurable singletons is absolutely continuous with respect to
counting measure. -/
theorem absolutelyContinuous_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) : μ ≪ count :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (by simp)

end MeasureTheory.Measure
