/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.Function.MeasurableSelection
import TauCeti.MeasureTheory.Measure.Mode

/-!
# Measurable choice of a point of maximal mass of a kernel

For a finite kernel into a nonempty countable space, a mode, that is, a point of maximal mass, can
be chosen measurably in the source variable. Applied to a posterior kernel, this selects a parameter
of maximal posterior probability.

## Main statements

* `ProbabilityTheory.Kernel.exists_measurable_forall_singleton_le`: a finite kernel into a
  countable space has a measurable choice of a point of maximal mass.

## Provenance

The statement is extracted from the proof of `hasArgminEstimator_zeroOneLoss` in Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache
2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/Probability/Decision/ZeroOneLoss.lean` by Rémy Degenne. The proof is different.
-/

public section

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Nonempty Y]

/-- For a finite kernel into a countable space, a point of maximal mass can be chosen measurably. -/
theorem ProbabilityTheory.Kernel.exists_measurable_forall_singleton_le [Countable Y]
    (κ : Kernel X Y) [IsFiniteKernel κ] :
    ∃ f : X → Y, Measurable f ∧ ∀ x y, κ x {y} ≤ κ x {f x} :=
  TauCeti.exists_measurable_forall_le (fun x y ↦ OrderDual.toDual (κ x {y}))
    (fun y y' ↦ measurableSet_le (κ.measurable_coe (measurableSet_singleton y))
      (κ.measurable_coe (measurableSet_singleton y')))
    fun x ↦ (κ x).exists_forall_measure_singleton_le
