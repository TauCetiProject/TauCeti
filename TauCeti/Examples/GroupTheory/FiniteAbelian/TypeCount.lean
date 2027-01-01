/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.FiniteAbelian.AutCount
import TauCeti.GroupTheory.FiniteAbelian.TypeCount

/-!
# Examples of the number of subgroups of a given type

The group `ZMod (p ^ 2) × ZMod p`, of type `(2, 1)`, has one trivial subgroup, `p + 1` subgroups
of order `p`, `p` cyclic subgroups of order `p ^ 2` and one subgroup of type `(2, 1)`. Its
injective endomorphisms number `p ^ 3 (p - 1) ^ 2`. The groups `(ZMod 2) ^ 4` and `(ZMod 3) ^ 4`
have `35` and `130` subgroups isomorphic to `(ZMod 2) ^ 2` and `(ZMod 3) ^ 2`, the Gaussian
binomial coefficient `[4, 2]_p`. The group `ZMod p` has no subgroup of type `(2)`.
-/

public section

open TauCeti FinAbPGroupClass YoungDiagram

/-- The group of type `(2, 1)` has one subgroup of type `∅`, the trivial subgroup: the product over
the columns of `∅` is empty. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩) //
      Nonempty (H ≃+ toGroup p 0)} = 1 := by
  rw [natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 0) (by simp)]
  simp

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
  rw [natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2) (by simp [rowLen_ofPartition])]
  simp [Finset.prod_range_succ, Multiset.filter_singleton, Multiset.filter_cons]

/-- The group of type `(2, 1)` has one subgroup of type `(2, 1)`, the whole group. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩) //
      Nonempty (H ≃+ toGroup p ⟨3, ⟨{2, 1}, by simp, rfl⟩⟩)} = 1 := by
  rw [natCard_addSubgroup_addEquiv_toGroup hp _ _ (N := 2)
    (by rw [rowLen_zero_ofPartition]; simp)]
  simp [Multiset.filter_singleton, Multiset.filter_cons]

/-- The injective endomorphisms of the group `ZMod (p ^ 2) × ZMod p` of type `(2, 1)` number
`(p ^ 3 - p ^ 2) (p ^ 2 - p) = p ^ 3 (p - 1) ^ 2`, which is also its number of automorphisms. The
generator of order `p ^ 2` goes to one of the `p ^ 3 - p ^ 2` elements of order `p ^ 2`, and the
generator of order `p` to one of the `p ^ 2 - p` elements killed by `p` outside the line spanned by
`p` times the first image. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {f : toGroup p ⟨3, Nat.Partition.singletonSecondRow 1⟩ →+
        toGroup p ⟨3, Nat.Partition.singletonSecondRow 1⟩ // Function.Injective f} =
      p ^ 3 * (p - 1) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hs : (⟨3, Nat.Partition.singletonSecondRow 1⟩ : FinAbPGroupClass).2.parts.sort (· ≥ ·) =
      [2, 1] :=
    Nat.Partition.sort_parts_singletonSecondRow 1
  rw [natCard_injective_toGroup hp, ← Fin.prod_congr' _ (by rw [hs]; rfl : 2 = _),
    Fin.prod_univ_two]
  calc _ = (p ^ 3 - p ^ 2) * (p ^ 2 - p) := by
        simp only [card_torsionBy_pow, hs]
        simp
    _ = p ^ 3 * (p - 1) ^ 2 := by
      rw [show p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) by rw [Nat.mul_sub_one, ← pow_succ],
        show p ^ 2 - p = p * (p - 1) by rw [Nat.mul_sub_one, ← sq]]
      ring

/-- The group `(ZMod 2) ^ 4` has `35` subgroups isomorphic to `(ZMod 2) ^ 2`. -/
example : Nat.card {H : AddSubgroup (toGroup 2 ⟨4, TauCeti.Nat.Partition.ones 4⟩) //
    Nonempty (H ≃+ toGroup 2 ⟨2, TauCeti.Nat.Partition.ones 2⟩)} = 35 := by
  rw [natCard_addSubgroup_addEquiv_toGroup_ones Nat.prime_two]
  simp [gaussianBinomial_succ_succ]

/-- The group `(ZMod 3) ^ 4` has `130` subgroups isomorphic to `(ZMod 3) ^ 2`. -/
example : Nat.card {H : AddSubgroup (toGroup 3 ⟨4, TauCeti.Nat.Partition.ones 4⟩) //
    Nonempty (H ≃+ toGroup 3 ⟨2, TauCeti.Nat.Partition.ones 2⟩)} = 130 := by
  rw [natCard_addSubgroup_addEquiv_toGroup_ones Nat.prime_three]
  simp [gaussianBinomial_succ_succ]

/-- The group `ZMod p` has no subgroup of type `(2)`. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (toGroup p ⟨1, TauCeti.Nat.Partition.ones 1⟩) //
      Nonempty (H ≃+ toGroup p ⟨2, Nat.Partition.indiscrete 2⟩)} = 0 := by
  rw [← Nat.le_zero, ← not_lt, natCard_addSubgroup_addEquiv_toGroup_pos_iff hp]
  intro h
  simpa [Multiset.filter_singleton] using colLen_le_of_le h 1
