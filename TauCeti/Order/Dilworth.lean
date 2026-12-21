/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Finset.Prod
public import TauCeti.Order.Dilworth.Matching

/-!
# Dilworth's theorem for finite partial orders

Every finite set `s` in a partial order can be partitioned into as many chains as the largest
size of an antichain contained in `s`. This file proves both halves of this min-max statement.

* Weak duality holds for an arbitrary relation: a chain meets an antichain in at most one point,
  so an antichain covered by finitely many chains has at most as many points as there are chains.
* Dilworth's theorem: some antichain `A ⊆ s` and some finite partition of `s` into chains have the
  same cardinality. By weak duality, `A` is then an antichain of maximum cardinality in `s`, and
  the partition has the fewest parts among all partitions of `s` into chains.

Both halves are read off from `TauCeti.Order.Dilworth.Basic`: weak duality is
`IsAntichain.card_le_card_of_chainCover`, and the chain partition is the one of
`Finset.exists_isAntichain_chainPartition`, repackaged as a `Finpartition`.

Fulkerson's form of Dilworth's theorem replaces chain partitions by matchings in the split
bipartite graph of a strict order `r` on `s`: a set `E` of pairs `(x, y)` with `r x y`, using each
point of `s` at most once as a first coordinate and at most once as a second coordinate. Following
the edges of `E` from a point gives a path, and the paths are chains; conversely, consecutive points
of the chains of a partition form a matching. Hence the largest antichain and the largest matching
have sizes adding up to `#s`. A split-graph matching is an order matching of
`TauCeti.Order.Dilworth.Matching` (`TauCeti.isSplitMatching_iff_isOrderMatching`), and the
matching results, including the matching built from a partition into chains, are read off from
the ones there.

## Main definitions

* `TauCeti.IsSplitMatching r s E`: `E` is a matching in the split bipartite graph of the relation
  `r` on `s`.

## Main results

* `IsAntichain.card_le_card_parts`: weak duality for finite partitions into chains.
* `Finset.exists_isAntichain_card_eq_card_parts`: Dilworth's theorem for a finite set in a partial
  order, or more generally for a transitive relation; taking `s = Finset.univ` gives it for a
  finite partial order.
* `TauCeti.isSplitMatching_iff_isOrderMatching`: split-graph matchings are order matchings.
* `TauCeti.IsSplitMatching.card_add_card_le_card`: an antichain and a split-graph matching of a
  strict order on `s` have at most `#s` elements and edges together.
* `TauCeti.exists_isAntichain_isSplitMatching_card_add_card_eq`: some antichain and some
  split-graph matching have exactly `#s` elements and edges together.

## References

* R. P. Dilworth, *A decomposition theorem for partially ordered sets*, Ann. of Math. (2) 51
  (1950), 161–166.
* F. Galvin, *A proof of Dilworth's chain decomposition theorem*, Amer. Math. Monthly 101 (1994),
  no. 4, 352–353.
* D. R. Fulkerson, *Note on Dilworth's decomposition theorem for partially ordered sets*, Proc.
  Amer. Math. Soc. 7 (1956), 701–702.
-/

public section

open Finset

variable {α : Type*}

/-! ### Weak duality -/

namespace IsAntichain

/-- **Weak duality** for partitions: an antichain contained in `s` has at most as many points as
any finite partition of `s` into chains has parts. -/
theorem card_le_card_parts [DecidableEq α] {r : α → α → Prop} {s A : Finset α}
    (hA : IsAntichain r (A : Set α)) (hAs : A ⊆ s) (P : Finpartition s)
    (hP : ∀ c ∈ P.parts, IsChain r (c : Set α)) : #A ≤ #P.parts :=
  hA.card_le_card_of_chainCover hP fun _ ha => P.exists_mem (hAs ha)

end IsAntichain

namespace Finset

/-! ### Dilworth's theorem -/

/-- **Dilworth's theorem.** For a transitive relation `r` (for instance `≤` in a preorder), a finite
set `s` contains an `r`-antichain `A` and has a finite partition into `r`-chains with exactly `#A`
parts. -/
theorem exists_isAntichain_card_eq_card_parts (r : α → α → Prop) [IsTrans α r] [DecidableEq α]
    (s : Finset α) :
    ∃ A ⊆ s, IsAntichain r (A : Set α) ∧ ∃ P : Finpartition s,
      (∀ c ∈ P.parts, IsChain r (c : Set α)) ∧ #A = #P.parts := by
  obtain ⟨A, C, hAs, hA, hC, hdisj, hcov, hcard⟩ := s.exists_isAntichain_chainPartition r
  have hbot : (⊥ : Finset α) ∉ C := fun h => (hC _ h).1.ne_empty rfl
  refine ⟨A, hAs, hA,
    Finpartition.ofErase C (Set.PairwiseDisjoint.supIndep (f := id) hdisj)
      (by rw [sup_eq_biUnion, hcov]),
    fun c hc => (hC c (mem_of_mem_erase hc)).2, ?_⟩
  rw [Finpartition.ofErase_parts, erase_eq_of_notMem hbot, hcard]

end Finset

/-! ### Matchings in the split graph -/

namespace TauCeti

open Finset

/-- `E` is a matching in the split bipartite graph of the relation `r` on `s`: its edges are pairs
`(x, y)` of points of `s` with `r x y`, and no two edges share a first coordinate or share a second
coordinate. A point may occur once as a first coordinate and once as a second coordinate. Thus `E`
is the edge set of a matching of the bipartite graph between two copies of `s` joining `x` in the
first copy to `y` in the second when `r x y`, recorded directly by its oriented edges. -/
structure IsSplitMatching (r : α → α → Prop) (s : Finset α) (E : Finset (α × α)) : Prop where
  /-- Both coordinates of every edge lie in `s`. -/
  subset : E ⊆ s ×ˢ s
  /-- Every edge `(x, y)` satisfies `r x y`. -/
  rel : ∀ e ∈ E, r e.1 e.2
  /-- No two edges share a first coordinate. -/
  injOn_fst : Set.InjOn Prod.fst (E : Set (α × α))
  /-- No two edges share a second coordinate. -/
  injOn_snd : Set.InjOn Prod.snd (E : Set (α × α))

/-- A split-graph matching of `r` on `s` is an order matching of `s` for `r`: the two notions carry
the same data. -/
theorem isSplitMatching_iff_isOrderMatching {r : α → α → Prop} {s : Finset α}
    {E : Finset (α × α)} : IsSplitMatching r s E ↔ s.IsOrderMatching r E :=
  ⟨fun h => ⟨fun _ he => (mem_product.1 (h.subset he)).1,
      fun _ he => (mem_product.1 (h.subset he)).2, fun _ he => h.rel _ he, h.injOn_fst,
      h.injOn_snd⟩,
    fun h => ⟨fun _ he => mem_product.2 ⟨h.fst_mem he, h.snd_mem he⟩, fun _ he => h.rel he,
      h.injOn_fst, h.injOn_snd⟩⟩

namespace IsSplitMatching

variable {r : α → α → Prop} {s A : Finset α} {E : Finset (α × α)}

/-- The empty set is a split-graph matching. -/
@[simp]
theorem empty (r : α → α → Prop) (s : Finset α) : IsSplitMatching r s ∅ :=
  ⟨empty_subset _, by simp, by simp, by simp⟩

/-- The first coordinates of the edges of a split-graph matching on `s` lie in `s`. -/
theorem image_fst_subset [DecidableEq α] (hE : IsSplitMatching r s E) : E.image Prod.fst ⊆ s :=
  fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_product.1 (hE.subset he)).1

/-- A split-graph matching on `s` has at most `#s` edges. -/
theorem card_le_card (hE : IsSplitMatching r s E) : #E ≤ #s := by
  classical
  exact card_image_of_injOn hE.injOn_fst ▸ Finset.card_le_card hE.image_fst_subset

/-- Mapping a split-graph matching along an embedding `f` which sends related points to related
points gives a split-graph matching on any finite set containing the image of `s`. -/
theorem map {β : Type*} {r' : β → β → Prop} {t : Finset β} (hE : IsSplitMatching r s E)
    (f : α ↪ β) (hf : ∀ ⦃x y⦄, r x y → r' (f x) (f y)) (hst : s.map f ⊆ t) :
    IsSplitMatching r' t (E.map (f.prodMap f)) := by
  refine ⟨fun e he => ?_, fun e he => ?_, ?_, ?_⟩
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_map.1 he
    obtain ⟨hx, hy⟩ := mem_product.1 (hE.subset hxy)
    exact mem_product.2 ⟨hst (mem_map_of_mem f hx), hst (mem_map_of_mem f hy)⟩
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_map.1 he
    exact hf (hE.rel _ hxy)
  · rintro _ he _ he' h
    obtain ⟨e, hmem, rfl⟩ := mem_map.1 he
    obtain ⟨e', hmem', rfl⟩ := mem_map.1 he'
    exact congrArg _ (hE.injOn_fst hmem hmem' (f.injective h))
  · rintro _ he _ he' h
    obtain ⟨e, hmem, rfl⟩ := mem_map.1 he
    obtain ⟨e', hmem', rfl⟩ := mem_map.1 he'
    exact congrArg _ (hE.injOn_snd hmem hmem' (f.injective h))

/-- **Weak duality for matchings.** An antichain in `s` and a matching in the split bipartite
graph of a strict order on `s` have at most `#s` points and edges together. -/
theorem card_add_card_le_card [IsStrictOrder α r] (hE : IsSplitMatching r s E)
    (hA : IsAntichain r (A : Set α)) (hAs : A ⊆ s) : #A + #E ≤ #s :=
  add_comm #A #E ▸ (isSplitMatching_iff_isOrderMatching.1 hE).card_add_card_le_of_isAntichain hAs hA

end IsSplitMatching

end TauCeti

/-! ### Matchings from chain partitions -/

namespace Finpartition

open Finset TauCeti

variable {r : α → α → Prop} [DecidableEq α] {s : Finset α}

/-- For a partition `P` of `s` into chains of a relation `r`, the split bipartite graph of `r` on
`s` has a matching with `#s - #P.parts` edges. -/
theorem exists_isSplitMatching_card_add_card_parts_eq (P : Finpartition s)
    (hP : ∀ c ∈ P.parts, IsChain r (c : Set α)) :
    ∃ E, IsSplitMatching r s E ∧ #E + #P.parts = #s := by
  -- `P.disjoint` is stated with `PairwiseDisjoint id`, which unfolds to `Pairwise Disjoint`.
  obtain ⟨E, hE, hcard⟩ := Finset.exists_isOrderMatching_of_chainPartition (r := r)
    (fun c hc => ⟨P.nonempty_of_mem_parts hc, hP c hc⟩) P.disjoint P.biUnion_parts
  exact ⟨E, isSplitMatching_iff_isOrderMatching.2 hE, hcard⟩

end Finpartition

namespace TauCeti

open Finset

/-- **Fulkerson's form of Dilworth's theorem.** For a transitive relation `r`, a finite set `s`
contains an antichain `A` and carries a matching `E` of the split bipartite graph of `r` on `s` with
`#A + #E = #s`. For a strict order, `TauCeti.IsSplitMatching.card_add_card_le_card` shows that `A`
is then a largest antichain and `E` a largest matching. -/
theorem exists_isAntichain_isSplitMatching_card_add_card_eq (r : α → α → Prop)
    [IsTrans α r] (s : Finset α) :
    ∃ A ⊆ s, IsAntichain r (A : Set α) ∧ ∃ E, IsSplitMatching r s E ∧ #A + #E = #s := by
  classical
  obtain ⟨A, C, hAs, hA, hC, hdisj, hcov, hcard⟩ := s.exists_isAntichain_chainPartition r
  obtain ⟨E, hE, hEcard⟩ := Finset.exists_isOrderMatching_of_chainPartition hC hdisj hcov
  exact ⟨A, hAs, hA, E, isSplitMatching_iff_isOrderMatching.2 hE, by omega⟩

end TauCeti
