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
import TauCeti.Data.Finset.Card
import TauCeti.Order.Partition.Refinement

/-!
# Atoms of the partition lattice

The atoms of the lattice of partitions of a finite set `s`, ordered by refinement, are the
partitions with one part `{i, j}`, `i ≠ j`, and singletons elsewhere. Such an atom refines `Q`
exactly when `i` and `j` share a part of `Q`, so `Q` lies above `∑ (#B).choose 2` atoms, the sum
over its parts `B`. In particular the lattice has `(#s).choose 2` atoms.

The two atoms with parts `{i, j}` and `{j, k}`, for different `i`, `j`, `k`, are linked: a partition
above both is above the atom with part `{i, k}`. So any two atoms are joined by a chain of linked
atoms.

## Main results

* `Finpartition.isAtom_iff_exists_pairPartition`: the atoms are the partitions
  `pairPartition s i j` with `i ≠ j`.
* `Finpartition.natCard_isAtom_and_le`: the number of atoms below a partition.
* `Finpartition.natCard_isAtom`: the number of atoms.
* `Finpartition.reflTransGen_linkedAtoms`: any two atoms are joined by a chain of linked atoms.

## References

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

/-- The partition with the part `{i, j}` and singletons elsewhere is an atom of the partition
lattice if and only if `i ≠ j`. -/
@[simp]
theorem isAtom_pairPartition_iff {hij : {i, j} ⊆ s} :
    IsAtom (pairPartition s i j hij) ↔ i ≠ j := by
  refine ⟨fun h => pairPartition_eq_bot_iff.not.1 h.1, fun hne =>
    ⟨pairPartition_eq_bot_iff.not.2 hne, fun R hR => ?_⟩⟩
  by_contra hbot
  obtain ⟨k, l, hkl, hne', hle⟩ := exists_pairPartition_le hbot
  -- The pair `{k, l}` lies in a part of `pairPartition s i j`, so it is `{i, j}`.
  have hks : k ∈ s := hkl (mem_insert_self k _)
  have hk := (pairPartition s i j hij).mem_part_self.2 hks
  have hl := pairPartition_le_iff.1 (hle.trans hR.le)
  have hpair := eq_pair_of_mem_parts_pairPartition (part_mem _ |>.2 hks) hk hl hne'
  rw [hpair] at hk hl
  have heq := (eq_pair_of_card_eq_two_of_mem (card_pair hne) hne' hk hl).symm
  exact hR.not_ge ((pairPartition_eq_pairPartition_iff hne').2 heq ▸ hle)

/-- **Atoms of the partition lattice.** They are the partitions with one part `{i, j}`, `i ≠ j`,
and singletons elsewhere. -/
theorem isAtom_iff_exists_pairPartition {P : Finpartition s} :
    IsAtom P ↔ ∃ i j, ∃ hij : {i, j} ⊆ s, i ≠ j ∧ pairPartition s i j hij = P := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, j, hij, hne, hle⟩ := exists_pairPartition_le h.1
    exact ⟨i, j, hij, hne, (h.le_iff.1 hle).resolve_left (pairPartition_eq_bot_iff.not.2 hne)⟩
  · rintro ⟨i, j, hij, hne, rfl⟩
    exact isAtom_pairPartition_iff.2 hne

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
    obtain ⟨i, j, hij, hne, rfl⟩ := isAtom_iff_exists_pairPartition.1 hatom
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
  obtain ⟨i, j, hij, hne, rfl⟩ := isAtom_iff_exists_pairPartition.1 hP
  obtain ⟨k, l, hkl, hne', rfl⟩ := isAtom_iff_exists_pairPartition.1 hQ
  obtain rfl | hjk := eq_or_ne j k
  · exact reflTransGen_linkedAtoms_pairPartition hne hne'
  · -- The atom with part `{j, k}` is linked to both.
    have hsub : {j, k} ⊆ s := by grind
    exact (reflTransGen_linkedAtoms_pairPartition (hjk := hsub) hne hjk).trans
      (reflTransGen_linkedAtoms_pairPartition hjk hne')

end Finpartition
