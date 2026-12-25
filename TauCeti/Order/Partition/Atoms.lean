/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Setoid
public import TauCeti.Order.Setoid.Geometric

/-!
# The atoms of the partitions of a finite set

In the refinement order on the partitions of a finite set `s`, the least element is the partition
into singletons. The atoms are the partitions `Finpartition.pairPartition s i j` with one part
`{i, j}` of two elements, all other points of `s` forming singletons, and every partition is the
least upper bound of the atoms below it.

For the partitions of a finite type these are the atoms `TauCeti.pairSetoid i j` of the lattice of
equivalence relations, under `Finpartition.equivSetoid`.

## Main results

* `Finpartition.ne_bot_iff_exists_mem_part_ne`: a partition is not the least one exactly when two
  different points share a part.
* `Finpartition.isAtom_iff`: the atoms are the partitions `pairPartition s i j` with `i ≠ j`.
* `Finpartition.instIsAtomistic`: the partitions of a finite set are atomistic.
* `Finpartition.equivSetoid_pairPartition`: the equivalence relation of `pairPartition univ i j`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3 (geometric lattices) and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} {i j : α}

/-- A partition of a finite set differs from the partition into singletons exactly when one of its
parts contains two different points. -/
theorem ne_bot_iff_exists_mem_part_ne {P : Finpartition s} :
    P ≠ ⊥ ↔ ∃ i, ∃ j ∈ P.part i, i ≠ j := by
  constructor
  · intro hP
    contrapose! hP
    refine le_bot_iff.1 (le_iff_forall_part_subset.2 fun a b hb ↦ hP a b hb ▸ ?_)
    exact (⊥ : Finpartition s).mem_part (P.part_nonempty.1 ⟨b, hb⟩)
  · rintro ⟨i, j, hj, hij⟩ rfl
    rw [part_bot ((part_nonempty _).1 ⟨j, hj⟩), mem_singleton] at hj
    exact hij hj.symm

/-- `pairPartition s i j` is an atom in the refinement order exactly when `i ≠ j`. -/
@[simp]
theorem isAtom_pairPartition_iff {hij : {i, j} ⊆ s} :
    IsAtom (pairPartition s i j hij) ↔ i ≠ j := by
  refine ⟨fun h ↦ pairPartition_eq_bot_iff.not.1 h.1, fun hne ↦
    ⟨pairPartition_eq_bot_iff.not.2 hne, fun P hP ↦ ?_⟩⟩
  by_contra hbot
  obtain ⟨a, b, hb, hab⟩ := ne_bot_iff_exists_mem_part_ne.1 hbot
  -- The points `a` and `b` share a part of `pairPartition s i j`, which can only be `{i, j}`.
  have hQ := part_mono hP.le a hb
  have ha : a ∈ s := P.part_nonempty.1 ⟨b, hb⟩
  have hpart := eq_pair_of_mem_parts_pairPartition ((part_mem _).2 ha) (mem_part _ ha) hQ hab
  have hai : a ∈ ({i, j} : Finset α) := hpart ▸ mem_part _ ha
  have hbi : b ∈ ({i, j} : Finset α) := hpart ▸ hQ
  refine hP.not_ge (pairPartition_le_iff.2 ?_)
  have := P.mem_part_comm.1 hb
  grind

/-- The atoms in the refinement order on the partitions of a finite set are the partitions with one
part of two elements and all other parts singletons. -/
protected theorem isAtom_iff {P : Finpartition s} :
    IsAtom P ↔ ∃ i j, ∃ hij : {i, j} ⊆ s, i ≠ j ∧ P = pairPartition s i j hij := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨i, j, hj, hne⟩ := ne_bot_iff_exists_mem_part_ne.1 h.1
    have hi : i ∈ s := P.part_nonempty.1 ⟨j, hj⟩
    have hij : {i, j} ⊆ s := insert_subset hi (singleton_subset_iff.2 (P.part_subset i hj))
    refine ⟨i, j, hij, hne, ((h.le_iff.1 (pairPartition_le_iff.2 hj)).resolve_left ?_).symm⟩
    exact pairPartition_eq_bot_iff.not.2 hne
  · rintro ⟨i, j, hij, hne, rfl⟩
    exact isAtom_pairPartition_iff.2 hne

/-- The partitions of a finite set, ordered by refinement, are atomistic: `P` is the least upper
bound of the partitions `pairPartition s i j` for the pairs of different points `i`, `j` lying in
one part of `P`. -/
instance instIsAtomistic : IsAtomistic (Finpartition s) where
  isLUB_atoms P := by
    refine ⟨{Q | IsAtom Q ∧ Q ≤ P}, ⟨fun Q hQ ↦ hQ.2, fun R hR ↦ ?_⟩, fun Q hQ ↦ hQ.1⟩
    refine le_iff_forall_part_subset.2 fun i j hj ↦ ?_
    have hi : i ∈ s := P.part_nonempty.1 ⟨j, hj⟩
    obtain rfl | hne := eq_or_ne i j
    · exact R.mem_part hi
    have hij : {i, j} ⊆ s := insert_subset hi (singleton_subset_iff.2 (P.part_subset i hj))
    exact pairPartition_le_iff.1
      (hR ⟨isAtom_pairPartition_iff.2 hne, pairPartition_le_iff.2 hj⟩ : pairPartition s i j hij ≤ R)

/-- The equivalence relation of the partition of a finite type with the part `{i, j}` and all other
parts singletons is `TauCeti.pairSetoid i j`. -/
@[simp]
theorem equivSetoid_pairPartition [Fintype α] {hij : {i, j} ⊆ (univ : Finset α)} :
    equivSetoid (pairPartition univ i j hij) = TauCeti.pairSetoid i j := by
  refine Setoid.ext fun a b ↦ ?_
  rw [equivSetoid_rel, TauCeti.pairSetoid_rel]
  by_cases ha : a ∈ ({i, j} : Finset α)
  · rw [part_pairPartition_of_mem ha]
    grind
  · rw [part_pairPartition_of_notMem (mem_univ a) ha]
    grind

end Finpartition
