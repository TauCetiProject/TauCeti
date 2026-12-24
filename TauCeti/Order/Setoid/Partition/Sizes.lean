/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.Bell.Finpartition
public import TauCeti.Order.Partition.Perm
public import TauCeti.Order.Partition.Setoid

/-!
# Block sizes of finite partitions

For a setoid on a finite type, `Setoid.blocks` (from `TauCeti.Order.Partition.Setoid`) is the
partition into equivalence classes.
`Setoid.sizes` records their sizes with multiplicity. A number occurs in this multiset exactly
when it is the size of the class of some label (`Setoid.mem_sizes_iff`). On the empty type
the multiset is empty.

Pullback by a permutation moves the blocks by the inverse permutation
(`Setoid.blocks_comap_perm`). Two setoids on the same finite type have equal size multisets
exactly when one is such a pullback of the other (`Setoid.sizes_eq_iff`). Thus a
permutation-invariant weight on labelled partitions depends only on their block sizes.

The block sizes are positive and add up to the number of labels, so they form a partition
`Setoid.sizesPartition` of `Nat.card α` in the sense of `Nat.Partition`. Every partition of
`Nat.card α` arises this way (`Setoid.sizesPartition_surjective`): a multiset `m` of positive
integers with sum `Nat.card α` is the size multiset of exactly `Multiset.bell m` setoids on `α`
(`Setoid.card_sizes`). By `Setoid.sizes_eq_iff` this is the size of each orbit of the relabelling
action: under a permutation-invariant law on the partitions of `α`, the probability that the
block sizes are `m` is `Multiset.bell m` times the probability of any one partition with these
block sizes.
-/

public section

namespace Setoid

variable {α : Type*}

section Blocks

variable [Fintype α] [DecidableEq α]

-- Simplify before comap_bot or comap_top removes the permutation.
/-- Pulling back a partition by a permutation moves its blocks by the inverse permutation. -/
@[simp↓]
theorem blocks_comap_perm (p : Setoid α) (σ : Equiv.Perm α) :
    (comap σ p).blocks = σ⁻¹ • p.blocks := by
  rw [eq_inv_smul_iff]
  apply Finpartition.ext_of_part
  intro a _
  obtain ⟨x, rfl⟩ := σ.surjective a
  ext b
  simp [Finset.mem_map_equiv, comap_rel]

end Blocks

open Classical in
/-- The multiset of sizes of the equivalence classes, one entry per block. -/
noncomputable def sizes [Finite α] (p : Setoid α) : Multiset ℕ :=
  letI := Fintype.ofFinite α
  p.blocks.parts.val.map Finset.card

/-- Compute the size multiset by taking the cardinality of each block. -/
theorem sizes_def [Fintype α] [DecidableEq α] (p : Setoid α) :
    p.sizes = p.blocks.parts.val.map Finset.card := by
  rw [sizes]
  congr!

/-- A number occurs among the block sizes exactly when some label has a class of that size. -/
@[simp]
theorem mem_sizes_iff [Finite α] (p : Setoid α) {k : ℕ} :
    k ∈ p.sizes ↔ ∃ a : α, Nat.card {b // p a b} = k := by
  classical
  let _ := Fintype.ofFinite α
  simp only [sizes_def, Multiset.mem_map, Finset.mem_val, ← p.mem_part_blocks,
    Nat.card_eq_finsetCard]
  constructor
  · rintro ⟨B, hB, hk⟩
    obtain ⟨a, -, rfl⟩ := p.blocks.part_surjOn (Finset.mem_coe.mpr hB)
    exact ⟨a, hk⟩
  · rintro ⟨a, hk⟩
    exact ⟨_, p.blocks.part_mem.mpr (Finset.mem_univ a), hk⟩

/-- A partition of the empty type has no block sizes. -/
@[simp]
theorem sizes_of_isEmpty [IsEmpty α] (p : Setoid α) : p.sizes = 0 := by
  classical
  let _ := Fintype.ofFinite α
  simp [sizes_def, Finpartition.parts_eq_empty_iff]

-- Simplify before comap_bot rewrites the pulled-back relation as a kernel.
/-- Relabelling preserves the multiset of block sizes. -/
@[simp↓]
theorem sizes_comap_perm [Finite α] (p : Setoid α) (σ : Equiv.Perm α) :
    (comap σ p).sizes = p.sizes := by
  classical
  let _ := Fintype.ofFinite α
  simp [sizes_def, Finpartition.parts_val_perm_smul, Multiset.map_map]

/-- Two finite partitions have the same multiset of block sizes exactly when one is
the pullback of the other by a permutation of the labels. -/
theorem sizes_eq_iff [Finite α] (p q : Setoid α) :
    p.sizes = q.sizes ↔ ∃ σ : Equiv.Perm α, comap σ p = q := by
  classical
  let _ := Fintype.ofFinite α
  constructor
  · intro h
    -- With one colour a block of size k has k copies of that colour. Match the blocks
    -- of q to those of p so that σ itself is the pullback map.
    obtain ⟨σ, hσ, -⟩ := Finpartition.exists_perm_smul_eq_of_map_map_eq
      (P := q.blocks) (Q := p.blocks) (κ := fun _ => ()) (κ' := fun _ => ()) (by
        simpa only [sizes_def, Multiset.map_map, Function.comp_def, Multiset.map_const',
          Finset.card_val] using congrArg (Multiset.map fun k => Multiset.replicate k ()) h.symm)
    refine ⟨σ, blocks_inj.mp ?_⟩
    rw [blocks_comap_perm, inv_smul_eq_iff, hσ]
  · rintro ⟨σ, rfl⟩
    exact (p.sizes_comap_perm σ).symm

/-- The block sizes of a partition of a finite type add up to the number of labels. -/
@[simp]
theorem sum_sizes [Finite α] (p : Setoid α) : p.sizes.sum = Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  rw [sizes_def, Finset.sum_map_val, p.blocks.sum_card_parts, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Every block of a partition is nonempty, so no block size is zero. -/
theorem zero_notMem_sizes [Finite α] (p : Setoid α) : 0 ∉ p.sizes := by
  rw [mem_sizes_iff]
  rintro ⟨a, ha⟩
  exact Nat.card_ne_zero.2 ⟨⟨⟨a, p.refl a⟩⟩, inferInstance⟩ ha

/-- The block sizes of a partition of a finite type `α`, as a partition of `Nat.card α`. -/
noncomputable def sizesPartition [Finite α] (p : Setoid α) : (Nat.card α).Partition where
  parts := p.sizes
  parts_pos hi := Nat.pos_of_ne_zero fun h => p.zero_notMem_sizes (h ▸ hi)
  parts_sum := p.sum_sizes

/-- The parts of `Setoid.sizesPartition p` are the block sizes of `p`. -/
@[simp]
theorem sizesPartition_parts [Finite α] (p : Setoid α) : p.sizesPartition.parts = p.sizes := by
  rw [sizesPartition]

/-- **Partitions with given block sizes.** If `m` is a multiset of positive integers with sum
`Nat.card α`, then exactly `Multiset.bell m` setoids on `α` have the block sizes `m`. -/
theorem card_sizes [Finite α] {m : Multiset ℕ} (hm : 0 ∉ m) (hs : m.sum = Nat.card α) :
    Nat.card {p : Setoid α // p.sizes = m} = m.bell := by
  classical
  let _ := Fintype.ofFinite α
  rw [← Finpartition.card_filter_map_card_parts_eq_bell (Finset.univ : Finset α) hm
    (by rw [hs, Finset.card_univ, Nat.card_eq_fintype_card]), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Finpartition.equivSetoid.symm.subtypeEquiv fun p => by
    rw [sizes_def, Finpartition.equivSetoid_symm_apply])

/-- A multiset is the size multiset of a partition of `α` exactly when its entries are positive
and add up to `Nat.card α`. -/
theorem exists_sizes_eq_iff [Finite α] {m : Multiset ℕ} :
    (∃ p : Setoid α, p.sizes = m) ↔ 0 ∉ m ∧ m.sum = Nat.card α := by
  refine ⟨fun ⟨p, hp⟩ => hp ▸ ⟨p.zero_notMem_sizes, p.sum_sizes⟩, fun ⟨hm, hs⟩ => ?_⟩
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 ((card_sizes hm hs).symm ▸ m.bell_pos)).1
  exact ⟨p, hp⟩

/-- Every partition of `Nat.card α` is the multiset of block sizes of a partition of `α`. -/
theorem sizesPartition_surjective [Finite α] :
    Function.Surjective (sizesPartition : Setoid α → (Nat.card α).Partition) := by
  intro q
  obtain ⟨p, hp⟩ := exists_sizes_eq_iff.2
    ⟨fun h => (q.parts_pos h).ne rfl, q.parts_sum⟩
  exact ⟨p, Nat.Partition.ext hp⟩

end Setoid
