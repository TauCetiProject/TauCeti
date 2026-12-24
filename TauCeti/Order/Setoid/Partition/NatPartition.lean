/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Order.Setoid.Partition.Sizes

/-!
# Natural partitions from finite setoid blocks

The block sizes of a setoid on a finite type form a `Nat.Partition` of the
cardinality of that type.  This packages the positivity and total-size facts
needed when finite labelled partitions are indexed by their block sizes.
The file also identifies restriction of a setoid with the pullback of its
finite partition of blocks along an arbitrary map.
-/

public section

open Finset

namespace Setoid

variable {α β : Type*}

section Sizes

variable [Finite α]

private theorem sizes_pos (p : Setoid α) {k : ℕ} (hk : k ∈ p.sizes) : 0 < k := by
  let _ := Fintype.ofFinite α
  classical
  obtain ⟨a, ha⟩ := (p.mem_sizes_iff).1 hk
  rw [← ha]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨a, p.refl a⟩⟩, inferInstance⟩

private theorem sizes_sum (p : Setoid α) : p.sizes.sum = Nat.card α := by
  let _ := Fintype.ofFinite α
  classical
  simpa [sizes_def] using p.blocks.sum_card_parts

/-- The multiset of block sizes is a partition of the cardinality of the carrier. -/
noncomputable def sizesPartition (p : Setoid α) : Nat.Partition (Nat.card α) := by
  letI := Fintype.ofFinite α
  classical
  exact {
    parts := p.sizes
    parts_pos := sizes_pos p
    parts_sum := sizes_sum p
  }

@[simp]
theorem sizesPartition_parts (p : Setoid α) : p.sizesPartition.parts = p.sizes :=
  by simp [sizesPartition]

@[simp]
theorem sizesPartition_sum (p : Setoid α) : p.sizes.sum = Nat.card α := by
  simpa using p.sizesPartition.parts_sum

end Sizes

section Comap

variable [Finite α] [Fintype β] [DecidableEq β]

variable (p : Setoid α) (f : β → α)

/-- The finite partition obtained by pulling back the blocks of `p` along `f`. -/
noncomputable def comapBlocks : Finpartition (univ : Finset β) := by
  let _ := Fintype.ofFinite α
  classical
  exact (p.blocks.restrict (by simp)).comap f

/-- The blocks of a pulled-back setoid are the pulled-back blocks of the original setoid.

The restriction first intersects the original blocks with the image of the map, then
pulls those nonempty intersections back to the source.  Empty intersections are
discarded by `Finpartition.comap`, just as empty equivalence classes cannot occur.
-/
@[simp↓]
theorem blocks_comap (p : Setoid α) (f : β → α) :
    (p.comap f).blocks = comapBlocks p f := by
  apply Finpartition.ext_of_part
  intro b _
  ext c
  simp [comapBlocks, Finpartition.mem_part_comap, Finpartition.part_restrict,
    Setoid.comap_rel]

end Comap

end Setoid
