/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Exterior vertex boundary: monotonicity, walks and intersections

The exterior vertex boundary `SimpleGraph.vertexBoundary` of a finite set of vertices in a
locally finite simple graph and its basic API live in `TauCeti.Combinatorics.SimpleGraph.Finite`.
This file adds monotonicity in the graph, non-adjacency across the boundary, crossing by walks,
and the boundary of an intersection.

## Main results

* `SimpleGraph.vertexBoundary_mono`: the boundary is monotone in the graph.
* `SimpleGraph.not_adj_of_notMem_union_vertexBoundary`: no edge joins `S` to the far side
  `(S ∪ G.vertexBoundary S)ᶜ`.
* `SimpleGraph.Walk.exists_mem_vertexBoundary`: any walk from `S` to its complement visits
  `G.vertexBoundary S`.
* `SimpleGraph.vertexBoundary_inter_subset`: the boundary of `X ∩ Y` lies inside
  `(G.vertexBoundary X ∩ Y) ∪ (G.vertexBoundary X ∩ G.vertexBoundary Y) ∪ (X ∩ G.vertexBoundary Y)`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

variable {G} in
theorem vertexBoundary_mono {H : SimpleGraph V} [H.LocallyFinite] (h : G ≤ H) (S : Finset V) :
    G.vertexBoundary S ⊆ H.vertexBoundary S := by
  intro w hw
  obtain ⟨hwS, x, hxS, hxw⟩ := mem_vertexBoundary.1 hw
  exact mem_vertexBoundary.2 ⟨hwS, x, hxS, h hxw⟩

variable {G} in
/-- No edge of `G` joins a vertex of `S` to a vertex outside `S ∪ G.vertexBoundary S`. -/
theorem not_adj_of_notMem_union_vertexBoundary {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∉ S ∪ G.vertexBoundary S) : ¬G.Adj a b := fun hab ↦
  hb (mem_union_right _
    (mem_vertexBoundary.2 ⟨fun hbS ↦ hb (mem_union_left _ hbS), a, ha, hab⟩))

variable {G} in
/-- Any walk starting in `S` and ending outside `S` visits the exterior vertex boundary of
`S`. -/
theorem Walk.exists_mem_vertexBoundary {S : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ w ∈ p.support, w ∈ G.vertexBoundary S := by
  obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (S : Set V) (mod_cast ha) (mod_cast hb)
  exact ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd,
    mem_vertexBoundary.2 ⟨mod_cast h2, d.fst, mod_cast h1, d.adj⟩⟩

/-- The exterior vertex boundary of `X ∩ Y` lies inside `(G.vertexBoundary X ∩ Y) ∪
(G.vertexBoundary X ∩ G.vertexBoundary Y) ∪ (X ∩ G.vertexBoundary Y)`. -/
theorem vertexBoundary_inter_subset (X Y : Finset V) :
    G.vertexBoundary (X ∩ Y) ⊆
      (G.vertexBoundary X ∩ Y) ∪ (G.vertexBoundary X ∩ G.vertexBoundary Y) ∪
        (X ∩ G.vertexBoundary Y) := by
  intro w hw
  obtain ⟨hwXY, a, ha, haw⟩ := mem_vertexBoundary.1 hw
  obtain ⟨haX, haY⟩ := mem_inter.1 ha
  by_cases hwX : w ∈ X
  · have hwY : w ∉ Y := fun h ↦ hwXY (mem_inter.2 ⟨hwX, h⟩)
    exact mem_union_right _ (mem_inter.2 ⟨hwX, mem_vertexBoundary.2 ⟨hwY, a, haY, haw⟩⟩)
  · have hwBX : w ∈ G.vertexBoundary X := mem_vertexBoundary.2 ⟨hwX, a, haX, haw⟩
    by_cases hwY : w ∈ Y
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hwBX, hwY⟩))
    · exact mem_union_left _
        (mem_union_right _ (mem_inter.2 ⟨hwBX, mem_vertexBoundary.2 ⟨hwY, a, haY, haw⟩⟩))

end SimpleGraph
