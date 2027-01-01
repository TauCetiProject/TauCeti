/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Points of maximal mass of a finite measure

A finite measure on a nonempty space with measurable singletons has a mode: a point whose mass is
at least the mass of every other point. The measurable choice of a mode for a kernel is
`ProbabilityTheory.Kernel.exists_measurable_forall_singleton_le`.

## Main statements

* `MeasureTheory.Measure.exists_forall_measure_singleton_le`: a finite measure has a point of
  maximal mass.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/ForMathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean` by Rémy Degenne, declaration of
the same name.
-/

public section

open Set

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]

/-- A finite measure on a nonempty space with measurable singletons has a point of maximal mass. If
the measure has no point of positive mass, any point will do. -/
theorem MeasureTheory.Measure.exists_forall_measure_singleton_le (μ : Measure Y)
    [IsFiniteMeasure μ] : ∃ z, ∀ y, μ {y} ≤ μ {z} := by
  by_cases! h : ∀ y, μ {y} = 0
  · exact ⟨Classical.arbitrary Y, fun y ↦ by simp [h y]⟩
  obtain ⟨y₀, hy₀⟩ := h
  -- Only finitely many points have mass at least `μ {y₀}`; take one of the largest mass.
  have h_fin : {y | μ {y₀} ≤ μ {y}}.Finite :=
    Measure.finite_const_le_meas_of_disjoint_iUnion μ (pos_iff_ne_zero.2 hy₀)
      measurableSet_singleton (fun _ _ hij ↦ disjoint_singleton.2 hij) (measure_ne_top μ _)
  obtain ⟨z, hz, hz_max⟩ := exists_max_image _ (fun y ↦ μ {y}) h_fin ⟨y₀, le_refl (μ {y₀})⟩
  exact ⟨z, fun y ↦ (le_total (μ {y₀}) (μ {y})).elim (hz_max y) fun hy ↦ hy.trans hz⟩
