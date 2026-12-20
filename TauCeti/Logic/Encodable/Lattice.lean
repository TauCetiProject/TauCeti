/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Encodable.Lattice
public import Mathlib.Order.Disjointed

/-!
# Disjointing a countable family of sets

Mathlib's `disjointed` makes a family of sets indexed by `ℕ` pairwise disjoint without changing
its union (`iUnion_disjointed`). A family `S` indexed by an encodable type `ι` is reindexed into
`ℕ` by `Encodable.decode₂`, which places `S y` at `encode y` (`Encodable.iUnion_decode₂_encode`)
and the empty set off the range of `encode`. `Encodable.iUnion_disjointed_iUnion_decode₂` says
that the members of the disjointed reindexed family at the indices `encode y` still cover
`⋃ y, S y`.
-/

public section

open Set

namespace Encodable

variable {ι α : Type*} [Encodable ι]

/-- Reindexing a family of sets into `ℕ` along `decode₂` places `S y` at `encode y`. -/
theorem iUnion_decode₂_encode (S : ι → Set α) (y : ι) :
    ⋃ y' ∈ decode₂ ι (encode y), S y' = S y := by
  simp [decode₂_encode]

/-- **Disjointing a family reindexed into `ℕ` keeps its union.** Reindex a family of sets `S`
along `decode₂`, placing `S y` at `encode y` and the empty set off the range of `encode`. Then the
members of its `disjointed` family at the indices `encode y` cover `⋃ y, S y`. -/
theorem iUnion_disjointed_iUnion_decode₂ (S : ι → Set α) :
    ⋃ y : ι, disjointed (fun k ↦ ⋃ y' ∈ decode₂ ι k, S y') (encode y) = ⋃ y, S y := by
  refine subset_antisymm
    (iUnion_mono fun y ↦ iUnion_decode₂_encode S y ▸ disjointed_subset _ _) fun x hx ↦ ?_
  rw [← iUnion_decode₂, ← iUnion_disjointed] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (disjointed_subset _ k hk)
  obtain rfl := mem_decode₂.1 hy
  exact mem_iUnion.2 ⟨y, hk⟩

end Encodable
