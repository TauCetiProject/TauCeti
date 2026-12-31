/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The parts of a refinement below each part

For finite partitions `Q ≤ P` of an element of a lattice, every part of `Q` lies below exactly one
part of `P`. A product over the parts of `Q` is therefore the product, over the parts `b` of `P`,
of the products over the parts of `Q` below `b`. In particular the numbers of parts of `Q` below
the parts of `P` are positive and add up to the number of parts of `Q`, and in a modular lattice
they are all `1` exactly when `Q = P`.

The refinement order is a locally finite order as soon as there are finitely many partitions, which
makes the incidence algebra of a lattice of set partitions available.

## Main results

* `Finpartition.prod_prod_filter_le`, `Finpartition.sum_sum_filter_le`: products and sums over the
  parts of `Q`, grouped by the parts of `P`.
* `Finpartition.sum_card_filter_le`: the number of parts of `Q`, counted by the parts of `P`.
* `Finpartition.eq_iff_forall_card_filter_le_eq_one`: `Q = P` exactly when each part of `P` has
  exactly one part of `Q` below it.
* `Finpartition.card_filter_subset_bot`: the partition of `s` into singletons has `#B` parts inside
  `B ⊆ s`.
* `Finpartition.exists_pairPartition_le`: a partition of a finite set other than the partition into
  singletons is refined by one whose only part with several points is a pair.

## References

* `prod_parts_eq_prod_prod_filter`, `nonempty_filter_subset` and `card_filter_bot_subset`, and the
  argument for the equality criterion inside `isPartitionMultiplicativeWith_one`, in
  `EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, treat partitions of a finset.
-/

public section

namespace Finpartition

open Finset

section Lattice

variable {α : Type*} [Lattice α] [OrderBot α] {a : α} {P Q : Finpartition a}

/-- If there are finitely many finite partitions of `a`, their refinement order is locally
finite. -/
instance instLocallyFiniteOrder [DecidableLE α] [Fintype (Finpartition a)] :
    LocallyFiniteOrder (Finpartition a) :=
  letI := decidableLTOfDecidableLE (α := Finpartition a)
  Fintype.toLocallyFiniteOrder

variable [DecidableLE α]

/-- If `Q` refines `P`, then some part of `Q` lies below each part of `P`. -/
theorem filter_le_nonempty (h : Q ≤ P) {b : α} (hb : b ∈ P.parts) :
    {c ∈ Q.parts | c ≤ b}.Nonempty :=
  filter_nonempty_iff.2 (exists_le_of_le h hb)

/-- If `Q` refines `P`, then a product over the parts of `Q` is the product, over the parts `b` of
`P`, of the products over the parts of `Q` below `b`. -/
@[to_additive /-- If `Q` refines `P`, then a sum over the parts of `Q` is the
sum, over the parts `b` of `P`, of the sums over the parts of `Q` below `b`. -/]
theorem prod_prod_filter_le {M : Type*} [CommMonoid M] (h : Q ≤ P) (g : α → M) :
    ∏ b ∈ P.parts, ∏ c ∈ Q.parts with c ≤ b, g c = ∏ c ∈ Q.parts, g c := by
  classical
  have hdisj : (P.parts : Set α).PairwiseDisjoint fun b ↦ {c ∈ Q.parts | c ≤ b} :=
    fun b hb b' hb' hne ↦ disjoint_filter.2 fun c hc hcb hcb' ↦
      hne (eq_of_le_of_le_of_ne_bot hb hb' hcb hcb' (Q.ne_bot hc))
  rw [← prod_biUnion hdisj]
  congr 1
  ext c
  simp only [mem_biUnion, mem_filter]
  exact ⟨fun ⟨_, _, hc, _⟩ ↦ hc, fun hc ↦ (le_def.1 h c hc).imp fun _ hb ↦ ⟨hb.1, hc, hb.2⟩⟩

/-- If `Q` refines `P`, then the numbers of parts of `Q` below the parts of `P` add up to the number
of parts of `Q`. -/
theorem sum_card_filter_le (h : Q ≤ P) : ∑ b ∈ P.parts, #{c ∈ Q.parts | c ≤ b} = #Q.parts := by
  simpa only [card_eq_sum_ones] using sum_sum_filter_le h fun _ ↦ 1

end Lattice

/-- A refinement `Q` of `P` is equal to `P` exactly when each part of `P` has exactly one part of
`Q` below it. -/
theorem eq_iff_forall_card_filter_le_eq_one {α : Type*} [Lattice α] [OrderBot α]
    [IsModularLattice α] [DecidableLE α] {a : α} {P Q : Finpartition a} (h : Q ≤ P) :
    Q = P ↔ ∀ b ∈ P.parts, #{c ∈ Q.parts | c ≤ b} = 1 := by
  have hpos : ∀ b ∈ P.parts, 1 ≤ #{c ∈ Q.parts | c ≤ b} := fun b hb ↦
    (filter_le_nonempty h hb).card_pos
  have hiff := sum_eq_sum_iff_of_le hpos
  rw [sum_card_filter_le h, ← card_eq_sum_ones] at hiff
  simp only [eq_comm (b := 1), ← hiff]
  exact ⟨fun hQP ↦ hQP ▸ rfl, fun hc ↦ eq_of_le_of_card_parts_le h hc.ge⟩

/-- The partition of `s` into singletons has `#B` parts inside a subset `B` of `s`. -/
theorem card_filter_subset_bot {α : Type*} [DecidableEq α] {s B : Finset α} (hB : B ⊆ s) :
    #{C ∈ (⊥ : Finpartition s).parts | C ⊆ B} = #B := by
  simp [parts_bot, filter_map, filter_mem_eq_inter, inter_eq_right.2 hB]

/-- A partition other than the partition into singletons is refined by a partition with a single
pair part. -/
theorem exists_pairPartition_le {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s}
    (hP : P ≠ ⊥) :
    ∃ i j, ∃ hij : {i, j} ⊆ s, i ≠ j ∧ pairPartition s i j hij ≤ P := by
  obtain ⟨B, hB, hB1⟩ : ∃ B ∈ P.parts, #B ≠ 1 := by
    simpa [eq_bot_iff_forall_card_eq_one] using hP
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1
    ((one_le_card.2 (P.nonempty_of_mem_parts hB)).lt_of_ne hB1.symm)
  exact ⟨i, j, insert_subset (P.le hB hi) (singleton_subset_iff.2 (P.le hB hj)), hij,
    pairPartition_le_iff.2 (P.part_eq_of_mem hB hi ▸ hj)⟩

end Finpartition
