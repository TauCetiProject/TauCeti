/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Countably many tests for finite measures

A countable generating π-system that contains the whole space determines a
finite measure. Index it by natural numbers to encode the values of measures.
-/

public section

open Set MeasureTheory

namespace MeasurableSpace

variable {X : Type*} [MeasurableSpace X] [CountablyGenerated X]

/-- A countable generating π-system with the whole space, indexed by natural numbers. -/
private theorem exists_measureTest (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    ∃ T : ℕ → Set X, IsPiSystem (range T) ∧ univ ∈ range T ∧
      ‹MeasurableSpace X› = generateFrom (range T) := by
  obtain ⟨C, hc, hpi, hu, he⟩ := exists_countable_isPiSystem_generateFrom (α := X)
  obtain ⟨T, rfl⟩ := hc.exists_eq_range ⟨_, hu⟩
  exact ⟨T, hpi, hu, he⟩

/-- A sequence of sets that determines finite measures. -/
noncomputable def measureTest (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    ℕ → Set X :=
  (exists_measureTest X).choose

theorem measurableSet_measureTest (i : ℕ) : MeasurableSet (measureTest X i) := by
  have he : ‹MeasurableSpace X› = generateFrom (range (measureTest X)) :=
    (exists_measureTest X).choose_spec.2.2
  exact (generateFrom_le_iff _).mp he.ge (mem_range_self i)

/-- Evaluations on the countable test family identify any finite measure. -/
theorem measure_eq_of_test_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ i, μ (measureTest X i) = ν (measureTest X i)) : μ = ν := by
  obtain ⟨hpi, hu, he⟩ := (exists_measureTest X).choose_spec
  apply Measure.ext_of_generateFrom_of_iUnion (range (measureTest X)) (fun _ ↦ univ) he hpi
    (iUnion_const _) (fun _ ↦ hu) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨I, rfl⟩
  exact h I

end MeasurableSpace
