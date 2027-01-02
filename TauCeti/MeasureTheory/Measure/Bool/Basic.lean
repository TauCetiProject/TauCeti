/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Masses of the two points of `Bool`

The singletons `{false}` and `{true}` are complementary in `Bool`, so under a finite measure the
real mass of either point is the total mass minus the mass of the other, and under a probability
measure it is one minus the mass of the other. The same holds for the two constant maps from a
type with one element to `Bool`. Moreover, a measure on `Bool` is determined by its masses at the
two points, and the negation exchanges them.

## Main statements

* `MeasureTheory.Measure.ext_bool`: measures on `Bool` with the same masses at `false` and `true`
  are equal;
* `MeasureTheory.Measure.map_not_apply_singleton`: the negation exchanges the masses at `false` and
  `true`;
* `MeasureTheory.measureReal_singleton_false`: under a finite measure, the mass at `false` is the
  total mass minus the mass at `true`;
* `MeasureTheory.probReal_singleton_true_eq_one_sub`: under a probability measure, the mass at
  `true` is one minus the mass at `false`;
* `MeasureTheory.measureReal_singleton_const_false`,
  `MeasureTheory.probReal_singleton_const_false_eq_one_sub`: the same for the constant maps
  `ι → Bool`, `ι` with one element.

## Provenance

`MeasureTheory.Measure.ext_bool` is adapted from Statlib (https://github.com/stat-lib/statlib),
commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Lorenzo Luccioli:
file `Statlib/ForMathlib/MeasureTheory/Measure/Bool.lean` by Lorenzo Luccioli; that file is
adapted from testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds) by
Rémy Degenne and Lorenzo Luccioli.
-/

public section

namespace MeasureTheory

/-- Two measures on `Bool` with the same masses at `false` and at `true` are equal. -/
@[ext]
theorem Measure.ext_bool {π₁ π₂ : Measure Bool}
    (h_false : π₁ {false} = π₂ {false}) (h_true : π₁ {true} = π₂ {true}) : π₁ = π₂ :=
  Measure.ext_iff_singleton.mpr (Bool.forall_bool.mpr ⟨h_false, h_true⟩)

/-- The mass at `b` of the image of `π` by the negation is the mass of `π` at `!b`. -/
@[simp]
theorem Measure.map_not_apply_singleton (π : Measure Bool) (b : Bool) :
    π.map not {b} = π {!b} := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b)]
  congr 1
  ext c
  simp [Bool.not_eq_eq_eq_not]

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
