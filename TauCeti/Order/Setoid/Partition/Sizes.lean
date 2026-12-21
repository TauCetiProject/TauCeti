/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Partition.Perm

/-!
# Block sizes of finite partitions

For a setoid on a finite type, `Setoid.blocks` is the partition into equivalence classes.
`Setoid.sizes` records their sizes with multiplicity. A number occurs in this multiset exactly
when it is the size of the class of some label (`Setoid.mem_sizes_iff`). On the empty type
the multiset is empty.

Pullback by a permutation moves the blocks by the inverse permutation
(`Setoid.blocks_comap_perm`). Two setoids on the same finite type have equal size multisets
exactly when one is such a pullback of the other (`Setoid.sizes_eq_iff`). Thus a
permutation-invariant weight on labelled partitions depends only on their block sizes.
-/

public section

namespace Setoid

variable {α : Type*}

section Blocks

variable [Fintype α] [DecidableEq α]

open Classical in
/-- The equivalence classes of a setoid as a finite partition of all labels.
The relation need not have a supplied decision procedure. -/
noncomputable def blocks (p : Setoid α) : Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid p

/-- The blocks agree with the partition computed using any decision procedure for `p`. -/
theorem blocks_def (p : Setoid α) [DecidableRel p.r] :
    p.blocks = Finpartition.ofSetoid p := by
  rw [blocks]
  congr!

-- Simplify membership before a pullback moves the blocks by a permutation.
/-- The block through `a` consists of the labels related to `a`. -/
@[simp↓]
theorem mem_part_blocks (p : Setoid α) {a b : α} :
    b ∈ p.blocks.part a ↔ p a b := by
  classical
  rw [blocks_def, Finpartition.mem_part_ofSetoid_iff_rel]

/-- A partition into blocks determines the equivalence relation. -/
theorem blocks_injective : Function.Injective (blocks : Setoid α → _) := by
  intro p q h
  exact Setoid.ext fun a b => by rw [← mem_part_blocks, ← mem_part_blocks q, h]

-- Cancel both occurrences of blocks before simplifying either pullback.
/-- Two setoids are equal exactly when they have the same blocks. -/
@[simp↓]
theorem blocks_inj {p q : Setoid α} : p.blocks = q.blocks ↔ p = q :=
  blocks_injective.eq_iff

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

end Setoid
