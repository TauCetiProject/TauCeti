/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.TypeCount

/-!
# Examples of the number of subgroups of a given type

The group `ZMod (p ^ 2) × ZMod p`, of type `(2, 1)`, has `p + 1` subgroups of order `p` and `p`
cyclic subgroups of order `p ^ 2`. The group `(ZMod 2) ^ 4` has `35` subgroups isomorphic to
`(ZMod 2) ^ 2`. The group `ZMod p` has no subgroup of type `(2)`.
-/

public section

open TauCeti FinAbPGroupClass YoungDiagram

/-- The group of type `(2, 1)` has `p + 1` subgroups of order `p`. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩) //
      Nonempty (H ≃+ toGroup p ⟨1, TauCeti.Nat.Partition.ones 1⟩)} = p + 1 := by
  rw [natCard_addSubgroup_addEquiv_toGroup_ones hp]
  simp [gaussianBinomial_succ_succ, add_comm]

/-- The group of type `(2, 1)` has `p` cyclic subgroups of order `p ^ 2`. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩) //
      Nonempty (H ≃+ toGroup p ⟨2, Nat.Partition.indiscrete 2⟩)} = p := by
  have h : ofPartition (Nat.Partition.indiscrete 2) ≤
      ofPartition (⟨{2, 1}, by simp, rfl⟩ : Nat.Partition 3) := by
    rw [← transpose_le_iff, le_iff_forall_rowLen_le]
    intro i
    simp only [rowLen_transpose, colLen_ofPartition]
    rcases i with _ | _ | i <;> simp [Multiset.filter_singleton]
  rw [natCard_addSubgroup_addEquiv_toGroup hp h (N := 2) (by simp [rowLen_ofPartition])]
  simp [Finset.prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]

/-- The group `(ZMod 2) ^ 4` has `35` subgroups isomorphic to `(ZMod 2) ^ 2`. -/
example : Nat.card {H : AddSubgroup (toGroup 2 ⟨4, TauCeti.Nat.Partition.ones 4⟩) //
    Nonempty (H ≃+ toGroup 2 ⟨2, TauCeti.Nat.Partition.ones 2⟩)} = 35 := by
  rw [natCard_addSubgroup_addEquiv_toGroup_ones Nat.prime_two]
  simp [gaussianBinomial_succ_succ]

/-- The group `ZMod p` has no subgroup of type `(2)`. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨1, TauCeti.Nat.Partition.ones 1⟩) //
      Nonempty (H ≃+ toGroup p ⟨2, Nat.Partition.indiscrete 2⟩)} = 0 := by
  rw [← Nat.le_zero, ← not_lt, natCard_addSubgroup_addEquiv_toGroup_pos_iff hp]
  intro h
  simpa [Multiset.filter_singleton] using colLen_le_of_le h 1
