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
measure it is one minus the mass of the other. The same holds for the two constant maps from a
type with one element to `Bool`.

## Main statements

* `MeasureTheory.measureReal_singleton_false`: under a finite measure, the mass at `false` is the
  total mass minus the mass at `true`;
* `MeasureTheory.probReal_singleton_false_eq_one_sub`,
  `MeasureTheory.probReal_singleton_true_eq_one_sub`: under a probability measure, the mass at
  either point is one minus the mass at the other;
* `MeasureTheory.measureReal_singleton_const_false`,
  `MeasureTheory.probReal_singleton_const_false_eq_one_sub`: the same for the constant maps
  `ι → Bool`, `ι` with one element.
-/

public section

namespace MeasureTheory

/-- On `Bool`, the mass of a finite measure at `false` is its total mass minus its mass at
`true`. -/
theorem measureReal_singleton_false {μ : Measure Bool} [IsFiniteMeasure μ] :
    μ.real {false} = μ.real Set.univ - μ.real {true} := by
  rw [← measureReal_compl (measurableSet_singleton true), Bool.compl_singleton, Bool.not_true]

/-- On `Bool`, the mass of a probability measure at `false` is one minus its mass at `true`. -/
theorem probReal_singleton_false_eq_one_sub {μ : Measure Bool} [IsProbabilityMeasure μ] :
    μ.real {false} = 1 - μ.real {true} := by
  rw [measureReal_singleton_false, probReal_univ]

/-- On `Bool`, the mass of a probability measure at `true` is one minus its mass at `false`. -/
theorem probReal_singleton_true_eq_one_sub {μ : Measure Bool} [IsProbabilityMeasure μ] :
    μ.real {true} = 1 - μ.real {false} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton false), Bool.compl_singleton,
    Bool.not_false]

/-- On the maps from a type with one element to `Bool`, the mass of a finite measure at the
constant map `false` is its total mass minus its mass at the constant map `true`. -/
theorem measureReal_singleton_const_false {ι : Type*} [Unique ι] {μ : Measure (ι → Bool)}
    [IsFiniteMeasure μ] :
    μ.real {fun _ ↦ false} = μ.real Set.univ - μ.real {fun _ ↦ true} := by
  rw [← measureReal_compl (measurableSet_singleton _),
    show ({fun _ ↦ true}ᶜ : Set (ι → Bool)) = {fun _ ↦ false} by
      ext v
      simp [funext_iff, Unique.forall_iff]]

/-- On the maps from a type with one element to `Bool`, the mass of a probability measure at the
constant map `false` is one minus its mass at the constant map `true`. -/
theorem probReal_singleton_const_false_eq_one_sub {ι : Type*} [Unique ι]
    {μ : Measure (ι → Bool)} [IsProbabilityMeasure μ] :
    μ.real {fun _ ↦ false} = 1 - μ.real {fun _ ↦ true} := by
  rw [measureReal_singleton_const_false, probReal_univ]

end MeasureTheory
