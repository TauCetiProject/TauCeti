/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Trim

/-!
# Positivity on open sets and restriction to the Borel sets

A measure on a topological space can be defined on a `σ`-algebra that is strictly finer than the
Borel `σ`-algebra. Open sets are Borel, so whether the measure is positive on nonempty open sets
can be seen on its restriction to the Borel sets.

## Main results

* `MeasureTheory.Measure.isOpenPosMeasure_trim_borel`: positivity on nonempty open sets passes to
  the restriction to the Borel sets.
-/

public section

namespace MeasureTheory.Measure

/-- If a measure is positive on nonempty open sets, then so is its restriction to the Borel sets. -/
theorem isOpenPosMeasure_trim_borel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] :
    @IsOpenPosMeasure X _ (borel X) (μ.trim OpensMeasurableSpace.borel_le) :=
  @IsOpenPosMeasure.mk X _ (borel X) _ fun U hU hne ↦ by
    rw [trim_measurableSet_eq _ (MeasurableSpace.measurableSet_generateFrom hU)]
    exact hU.measure_ne_zero μ hne

end MeasureTheory.Measure
