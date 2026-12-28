/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Atoms.Linked
public import TauCeti.Order.Partition.Finpartition
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The atoms of the partitions of a finite set

In the refinement order on the partitions of a finite set `s`, the least element is the partition
into singletons. The atoms are the partitions `Finpartition.pairPartition s i j` with one part
`{i, j}` of two elements, all other points of `s` forming singletons, and every partition is the
least upper bound of the atoms below it.

For the partitions of a finite type these are the atoms `TauCeti.pairSetoid i j` of the lattice of
equivalence relations, by `Finpartition.equivSetoid_pairPartition`.

The atom with part `{i, j}` refines `Q` exactly when `i` and `j` share a part of `Q`, so `Q` lies
above `∑ (#B).choose 2` atoms, the sum over its parts `B`. In particular the lattice has
`(#s).choose 2` atoms.

The two atoms with parts `{i, j}` and `{j, k}`, for different `i`, `j`, `k`, are linked: a partition
above both is above the atom with part `{i, k}`. So any two atoms are joined by a chain of linked
atoms.

## Main results

* `Finpartition.isAtom_iff`: the atoms are the partitions `pairPartition s i j` with `i ≠ j`.
* `Finpartition.instIsAtomistic`: the partitions of a finite set are atomistic.
* `Finpartition.pairPartition_eq_pairPartition_iff`: different pairs give different atoms.
* `Finpartition.natCard_isAtom_and_le`: the number of atoms below a partition.
* `Finpartition.natCard_isAtom`: the number of atoms.
* `Finpartition.reflTransGen_linkedAtoms`: any two atoms are joined by a chain of linked atoms.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3 (geometric lattices) and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.5.
* `le_and_posetRank_eq_one_iff_exists_blockPartition` and
  `card_le_posetRank_eq_one_setPartitionLattice` in
  `EnumerativeCombinatorics/ExponentialFormula/PartitionLatticeRank.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, describe and count the partitions of rank one below a
  partition of `Fin n`. They are adapted here to atoms and to partitions of a finset.
-/

public section

open Finset Relation

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} {i j : α}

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
    exact ⟨i, j, hij, hne,
      ((h.le_iff_eq (pairPartition_eq_bot_iff.not.2 hne)).1 (pairPartition_le_iff.2 hj)).symm⟩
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

/-- Two partitions with a single pair part are equal if and only if the pairs are. -/
theorem pairPartition_eq_pairPartition_iff {k l : α} {hij : {i, j} ⊆ s} {hkl : {k, l} ⊆ s}
    (hne : i ≠ j) :
    pairPartition s i j hij = pairPartition s k l hkl ↔ ({i, j} : Finset α) = {k, l} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine eq_pair_of_mem_parts_pairPartition (hij := hkl) ?_ (mem_insert_self i _)
      (mem_insert_of_mem (mem_singleton_self j)) hne
    exact h ▸ mem_parts_pairPartition.2 (Or.inl rfl)
  · ext B
    rw [mem_parts_pairPartition, mem_parts_pairPartition, h]

/-- The number of atoms of the partition lattice below `Q` is the number of pairs of points that
share a part of `Q`. -/
theorem natCard_isAtom_and_le (Q : Finpartition s) :
    Nat.card {P : Finpartition s // IsAtom P ∧ P ≤ Q} = ∑ B ∈ Q.parts, (#B).choose 2 := by
  classical
  have hF : ∀ t ∈ Q.parts.biUnion (powersetCard 2), ∃ P : Finpartition s, ∃ i j,
      ∃ hij : {i, j} ⊆ s, i ≠ j ∧ t = {i, j} ∧ pairPartition s i j hij = P := by
    intro t ht
    obtain ⟨B, hB, htB⟩ := mem_biUnion.1 ht
    obtain ⟨htB, ht2⟩ := mem_powersetCard.1 htB
    obtain ⟨i, j, hne, rfl⟩ := card_eq_two.1 ht2
    exact ⟨_, i, j, htB.trans (Q.le hB), hne, rfl, rfl⟩
  choose F hF using hF
  have hdisj : (Q.parts : Set (Finset α)).PairwiseDisjoint (powersetCard 2) :=
    fun _ hB _ hC hBC =>
      (Q.disjoint hB hC hBC).powersetCard_powersetCard_finset (Or.inl two_ne_zero)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_congr rfl fun B _ =>
    card_powersetCard 2 B, ← card_biUnion hdisj]
  symm
  refine card_bij F (fun t ht => ?_) (fun t ht u hu h => ?_) fun P hP => ?_
  · obtain ⟨i, j, hij, hne, rfl, hP⟩ := hF t ht
    obtain ⟨B, hB, htB⟩ := mem_biUnion.1 ht
    have hsub := (mem_powersetCard.1 htB).1
    rw [mem_filter_univ, ← hP, isAtom_pairPartition_iff, pairPartition_le_iff,
      Q.part_eq_of_mem hB (hsub (mem_insert_self i _))]
    exact ⟨hne, hsub (mem_insert_of_mem (mem_singleton_self j))⟩
  · obtain ⟨i, j, hij, hne, hteq, hP⟩ := hF t ht
    obtain ⟨k, l, hkl, -, hueq, hP'⟩ := hF u hu
    rw [hteq, hueq]
    exact (pairPartition_eq_pairPartition_iff hne).1 (hP.trans (h.trans hP'.symm))
  · obtain ⟨hatom, hle⟩ := (mem_filter_univ P).1 hP
    obtain ⟨i, j, hij, hne, rfl⟩ := Finpartition.isAtom_iff.1 hatom
    have hi : i ∈ s := hij (mem_insert_self i _)
    have ht : {i, j} ∈ Q.parts.biUnion (powersetCard 2) :=
      mem_biUnion.2 ⟨Q.part i, Q.part_mem.2 hi, mem_powersetCard.2 ⟨insert_subset
        (Q.mem_part_self.2 hi) (singleton_subset_iff.2 (pairPartition_le_iff.1 hle)),
        card_pair hne⟩⟩
    obtain ⟨k, l, hkl, -, heq, hP'⟩ := hF _ ht
    exact ⟨_, ht, hP'.symm.trans ((pairPartition_eq_pairPartition_iff hne).2 heq).symm⟩

/-- The lattice of partitions of `s` has `(#s).choose 2` atoms. -/
@[simp]
theorem natCard_isAtom : Nat.card {P : Finpartition s // IsAtom P} = (#s).choose 2 := by
  have h := natCard_isAtom_and_le (⊤ : Finpartition s)
  simp only [le_top, and_true] at h
  rw [h]
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [(parts_eq_empty_iff (P := (⊤ : Finpartition (∅ : Finset α)))).2 bot_eq_empty.symm,
      sum_empty, card_empty, Nat.choose_zero_succ]
  · rw [parts_top hs.ne_empty, sum_singleton]

/-- The lattice of partitions of `s` has an atom if and only if `s` has at least two points. -/
theorem nonempty_isAtom_iff : Nonempty {P : Finpartition s // IsAtom P} ↔ 1 < #s := by
  rw [← _root_.Finite.card_pos_iff, natCard_isAtom, Nat.pos_iff_ne_zero, ne_eq,
    Nat.choose_eq_zero_iff, not_lt, Nat.succ_le_iff]

/-- The atoms of a partition lattice with parts `{i, j}` and `{j, k}` are equal or linked. -/
private theorem reflTransGen_linkedAtoms_pairPartition {i j k : α} {hij : {i, j} ⊆ s}
    {hjk : {j, k} ⊆ s} (hne : i ≠ j) (hne' : j ≠ k) :
    ReflTransGen TauCeti.LinkedAtoms (pairPartition s i j hij) (pairPartition s j k hjk) := by
  obtain rfl | hik := eq_or_ne i k
  · rw [(pairPartition_eq_pairPartition_iff (hkl := hjk) hne).2 (pair_comm i j)]
  refine .single (TauCeti.linkedAtoms_iff.2 ⟨isAtom_pairPartition_iff.2 hne,
    isAtom_pairPartition_iff.2 hne', fun R hR hR' => ?_⟩)
  have hsub : {i, k} ⊆ s := by grind
  rw [pairPartition_le_iff] at hR hR'
  refine ⟨pairPartition s i k hsub, isAtom_pairPartition_iff.2 hik, pairPartition_le_iff.2 ?_,
    (pairPartition_eq_pairPartition_iff hik).not.2 fun h => ?_,
    (pairPartition_eq_pairPartition_iff hik).not.2 fun h => ?_⟩
  · rwa [← R.part_eq_of_mem (R.part_mem.2 (hsub (mem_insert_self i _))) hR]
  -- The point `j` lies in `{i, j}` and in `{j, k}`, but not in `{i, k}`.
  all_goals
    have := Finset.ext_iff.1 h j
    grind

/-- Any two atoms of a partition lattice are joined by a chain of linked atoms. -/
theorem reflTransGen_linkedAtoms {P Q : Finpartition s} (hP : IsAtom P) (hQ : IsAtom Q) :
    ReflTransGen TauCeti.LinkedAtoms P Q := by
  obtain ⟨i, j, hij, hne, rfl⟩ := Finpartition.isAtom_iff.1 hP
  obtain ⟨k, l, hkl, hne', rfl⟩ := Finpartition.isAtom_iff.1 hQ
  obtain rfl | hjk := eq_or_ne j k
  · exact reflTransGen_linkedAtoms_pairPartition hne hne'
  · -- The atom with part `{j, k}` is linked to both.
    have hsub : {j, k} ⊆ s := by grind
    exact (reflTransGen_linkedAtoms_pairPartition (hjk := hsub) hne hjk).trans
      (reflTransGen_linkedAtoms_pairPartition hjk hne')

end Finpartition
