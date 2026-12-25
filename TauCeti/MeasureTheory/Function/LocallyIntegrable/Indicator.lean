/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Local integrability of indicator functions

## Main results

* `MeasureTheory.locallyIntegrable_indicator_one`: the indicator function of a measurable set is
  locally integrable for a locally finite measure.
-/

public section

namespace MeasureTheory

/-- The indicator function of a measurable set is locally integrable for a locally finite
measure. -/
theorem locallyIntegrable_indicator_one {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [One E] (μ : Measure X) [IsLocallyFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) : LocallyIntegrable (A.indicator (1 : X → E)) μ :=
  (locallyIntegrable_const 1).indicator hA

end MeasureTheory
