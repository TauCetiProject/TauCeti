/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Prod
public import TauCeti.Order.Dilworth.Matching

/-!
# Matchings in the split bipartite graph

Fulkerson's form of Dilworth's theorem replaces chain partitions by matchings in the split
bipartite graph of a strict order `r` on a finite set `s`: a set `E` of pairs `(x, y)` with `r x y`,
using each point of `s` at most once as a first coordinate and at most once as a second coordinate.
Such a matching is an order matching of `TauCeti.Order.Dilworth.Matching`
(`TauCeti.isSplitMatching_iff_isOrderMatching`), and the results on matchings, such as weak duality
with antichains, the matching built from a partition into chains and Dilworth's theorem itself, are
in `TauCeti.Order.Dilworth.Basic` and `TauCeti.Order.Dilworth.Matching`.

## Main definitions

* `TauCeti.IsSplitMatching r s E`: `E` is a matching in the split bipartite graph of the relation
  `r` on `s`.

## Main results

* `TauCeti.isSplitMatching_iff_isOrderMatching`: split-graph matchings are order matchings.

## References

* D. R. Fulkerson, *Note on Dilworth's decomposition theorem for partially ordered sets*, Proc.
  Amer. Math. Soc. 7 (1956), 701–702.
-/

public section

open Finset

variable {α : Type*}

/-! ### Matchings in the split graph -/

namespace TauCeti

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

variable {r : α → α → Prop} {s : Finset α} {E : Finset (α × α)}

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

end IsSplitMatching

end TauCeti
