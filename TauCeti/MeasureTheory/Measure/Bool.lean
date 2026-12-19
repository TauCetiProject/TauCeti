/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Masses of the two points of `Bool`

The singletons `{false}` and `{true}` are complementary in `Bool`, so under a finite measure the
real mass of either point is the total mass minus the mass of the other, and under a probability
measure it is one minus the mass of the other.

## Main statements

* `MeasureTheory.measureReal_singleton_false`: under a finite measure, the mass at `false` is the
  total mass minus the mass at `true`;
* `MeasureTheory.probReal_singleton_true_eq_one_sub`: under a probability measure, the mass at
  `true` is one minus the mass at `false`.
-/

public section

namespace MeasureTheory

/-- On `Bool`, the mass of a finite measure at `false` is its total mass minus its mass at
`true`. -/
theorem measureReal_singleton_false {μ : Measure Bool} [IsFiniteMeasure μ] :
    μ.real {false} = μ.real Set.univ - μ.real {true} := by
  rw [← measureReal_compl (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]

/-- On `Bool`, the mass of a probability measure at `true` is one minus its mass at `false`. -/
theorem probReal_singleton_true_eq_one_sub {μ : Measure Bool} [IsProbabilityMeasure μ] :
    μ.real {true} = 1 - μ.real {false} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton false), Bool.compl_singleton,
    Bool.not_false]

end MeasureTheory
