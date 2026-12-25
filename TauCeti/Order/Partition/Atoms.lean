/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Partition.Finpartition
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Atoms of the partition lattice

The atoms of the lattice of partitions of a finite set `s`, ordered by refinement, are the
partitions with one part `{i, j}`, `i ≠ j`, and singletons elsewhere. Such an atom refines `Q`
exactly when `i` and `j` share a part of `Q`, so `Q` lies above `∑ (#B).choose 2` atoms, the sum
over its parts `B`. In particular the lattice has `(#s).choose 2` atoms.

## Main results

* `Finpartition.isAtom_iff_exists_pairPartition`: the atoms are the partitions
  `pairPartition s i j` with `i ≠ j`.
* `Finpartition.pairPartition_eq_pairPartition_iff`: such a partition determines the pair `{i, j}`.
* `Finpartition.natCard_isAtom_and_le`: the number of atoms below a partition.
* `Finpartition.natCard_isAtom`: the number of atoms.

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

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} {i j k l : α}

/-- Two partitions with a single pair part are equal if and only if the pairs are. -/
theorem pairPartition_eq_pairPartition_iff {hij : {i, j} ⊆ s} {hkl : {k, l} ⊆ s} (hne : i ≠ j) :
    pairPartition s i j hij = pairPartition s k l hkl ↔ ({i, j} : Finset α) = {k, l} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine eq_pair_of_mem_parts_pairPartition (hij := hkl) ?_ (mem_insert_self i _)
      (mem_insert_of_mem (mem_singleton_self j)) hne
    exact h ▸ mem_parts_pairPartition.2 (Or.inl rfl)
  · ext B
    rw [mem_parts_pairPartition, mem_parts_pairPartition, h]

/-- A partition other than the partition into singletons is refined by a partition with a single
pair part. -/
theorem exists_pairPartition_le {P : Finpartition s} (hP : P ≠ ⊥) :
    ∃ i j, ∃ hij : {i, j} ⊆ s, i ≠ j ∧ pairPartition s i j hij ≤ P := by
  obtain ⟨B, hB, hB1⟩ : ∃ B ∈ P.parts, #B ≠ 1 := by
    simpa [eq_bot_iff_forall_card_eq_one] using hP
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1
    ((one_le_card.2 (P.nonempty_of_mem_parts hB)).lt_of_ne hB1.symm)
  exact ⟨i, j, insert_subset (P.le hB hi) (singleton_subset_iff.2 (P.le hB hj)), hij,
    pairPartition_le_iff.2 (P.part_eq_of_mem hB hi ▸ hj)⟩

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
  have heq : ({k, l} : Finset α) = {i, j} := by grind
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
  have hdisj : (Q.parts : Set (Finset α)).PairwiseDisjoint (powersetCard 2) := by
    refine fun B hB C hC hBC => disjoint_left.2 fun t htB htC => ?_
    obtain ⟨htB, ht2⟩ := mem_powersetCard.1 htB
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #t)
    exact hBC (Q.eq_of_mem_parts hB hC (htB hx) ((mem_powersetCard.1 htC).1 hx))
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

end Finpartition
