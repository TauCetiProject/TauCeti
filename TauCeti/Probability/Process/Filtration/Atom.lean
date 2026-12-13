/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.MeasurableSpace.Atom

/-!
# Atom partitions of finite filtration levels

The measurable atoms of finite σ-algebras in a filtration form nested finite measurable
partitions. A sequence through a fixed horizon is extended constantly after that horizon.
-/

public section

open MeasureTheory Set TauCeti

namespace MeasureTheory.Filtration

variable {Ω : Type*}

/-- The atoms of the levels `F 0, …, F n` of a filtration by finite σ-algebras, extended by the
atoms of `F n` after time `n`. They form finite measurable partitions refining each other, and
each part is a measurable atom of its level. -/
theorem exists_atom_partitions {m : MeasurableSpace Ω} (F : Filtration ℕ m) {n : ℕ}
    (hfin : ∀ j ≤ n, {A : Set Ω | MeasurableSet[F j] A}.Finite) :
    ∃ At : ℕ → Finset (Set Ω), (∀ k, (∀ A ∈ At k, MeasurableSet[m] A) ∧
      Setoid.IsPartition (At k : Set (Set Ω))) ∧
      (∀ k, ∀ A ∈ At (k + 1), ∃ B ∈ At k, A ⊆ B) ∧
      ∀ k ≤ n, ∀ A ∈ At k, MeasurableSet[F k] A ∧ ∃ z, A = @measurableAtom Ω (F k) z := by
  have hfin' (k : ℕ) : {s : Set Ω | MeasurableSet[F (min k n)] s}.Finite :=
    hfin _ (min_le_right k n)
  refine ⟨fun k => (finite_range_measurableAtom (hfin' k)).toFinset,
    fun k => ⟨fun A hA => by
      obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
      exact F.le _ _ (measurableSet_measurableAtom_of_finite (hfin' k) x), by
      rw [Set.Finite.coe_toFinset]
      exact isPartition_range_measurableAtom⟩, fun k A hA => ?_, fun k hk A hA => ?_⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨z, rfl⟩,
      measurableAtom_subset_of_le (F.mono (min_le_min_right n k.le_succ)) z⟩
  · obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 hA
    rw [min_eq_left hk]
    exact ⟨measurableSet_measurableAtom_of_finite (hfin k hk) z, z, rfl⟩

end MeasureTheory.Filtration
