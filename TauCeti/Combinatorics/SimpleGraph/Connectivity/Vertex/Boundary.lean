/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Exterior vertex boundary of a finite vertex set

This file defines the exterior vertex boundary `SimpleGraph.vertexBoundary` of a finite set of
vertices in a locally finite simple graph and develops its basic API: membership, monotonicity,
disjointness, crossing by walks, equivariance under graph isomorphisms, inclusion for
intersections, and complement boundary properties.

## Main definitions and results

* `SimpleGraph.vertexBoundary`: the vertices outside `S` adjacent to at least one vertex of `S`.
* `SimpleGraph.vertexBoundary_def`, `SimpleGraph.mem_vertexBoundary`,
  `SimpleGraph.vertexBoundary_empty`,
  `SimpleGraph.vertexBoundary_singleton`, `SimpleGraph.vertexBoundary_mono`,
  `SimpleGraph.disjoint_vertexBoundary`, `SimpleGraph.not_adj_of_notMem_union_vertexBoundary`:
  basic characterization and non-adjacency across the boundary.
* `SimpleGraph.Walk.exists_mem_vertexBoundary`: any walk from `S` to its complement visits
  `G.vertexBoundary S`.
* `SimpleGraph.Iso.vertexBoundary_image`: graph isomorphisms commute with `vertexBoundary`.
* `SimpleGraph.vertexBoundary_inter_subset`: the boundary of `X ∩ Y` lies inside
  `(G.vertexBoundary X ∩ Y) ∪ (G.vertexBoundary X ∩ G.vertexBoundary Y) ∪ (X ∩ G.vertexBoundary Y)`.
* `SimpleGraph.vertexBoundary_univ` and `SimpleGraph.vertexBoundary_compl_union_subset`:
  boundary of `univ` and of the far side `(S ∪ G.vertexBoundary S)ᶜ` on a finite vertex type.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- The exterior vertex boundary of a vertex set `S`: the vertices outside `S` adjacent to at
least one vertex of `S`. -/
def vertexBoundary (S : Finset V) : Finset V :=
  (S.biUnion fun v ↦ G.neighborFinset v) \ S

theorem vertexBoundary_def (S : Finset V) :
    G.vertexBoundary S = (S.biUnion fun v ↦ G.neighborFinset v) \ S :=
  (rfl)

variable {G} in
@[simp]
theorem mem_vertexBoundary {S : Finset V} {w : V} :
    w ∈ G.vertexBoundary S ↔ w ∉ S ∧ ∃ x ∈ S, G.Adj x w := by
  simp [vertexBoundary, and_comm]

@[simp]
theorem vertexBoundary_empty : G.vertexBoundary ∅ = ∅ := by
  simp [vertexBoundary]

@[simp]
theorem vertexBoundary_singleton (v : V) : G.vertexBoundary {v} = G.neighborFinset v := by
  ext w
  simp only [mem_vertexBoundary, mem_singleton, exists_eq_left, mem_neighborFinset]
  exact ⟨And.right, fun h ↦ ⟨h.ne', h⟩⟩

variable {G} in
theorem vertexBoundary_mono {H : SimpleGraph V} [H.LocallyFinite] (h : G ≤ H) (S : Finset V) :
    G.vertexBoundary S ⊆ H.vertexBoundary S := by
  intro w hw
  obtain ⟨hwS, x, hxS, hxw⟩ := mem_vertexBoundary.1 hw
  exact mem_vertexBoundary.2 ⟨hwS, x, hxS, h hxw⟩

theorem disjoint_vertexBoundary (S : Finset V) : Disjoint S (G.vertexBoundary S) :=
  Finset.disjoint_left.2 fun _ hw hwb ↦ (mem_vertexBoundary.1 hwb).1 hw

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

variable {G} in
/-- Graph isomorphisms commute with taking the exterior vertex boundary. -/
theorem Iso.vertexBoundary_image {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [H.LocallyFinite] (φ : G ≃g H) (S : Finset V) :
    H.vertexBoundary (S.image φ) = (G.vertexBoundary S).image φ := by
  ext w
  simp only [mem_vertexBoundary, mem_image]
  constructor
  · rintro ⟨hw, x, ⟨a, ha, rfl⟩, hax⟩
    refine ⟨φ.symm w, ⟨fun h ↦ hw ⟨φ.symm w, h, φ.apply_symm_apply w⟩, a, ha, ?_⟩,
      φ.apply_symm_apply w⟩
    exact φ.map_adj_iff.1 (by simpa using hax)
  · rintro ⟨y, ⟨hy, a, ha, hay⟩, rfl⟩
    refine ⟨fun ⟨b, hb, hby⟩ ↦ hy (φ.injective hby ▸ hb), φ a, ⟨a, ha, rfl⟩, φ.map_adj_iff.2 hay⟩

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

section Fintype

variable [Fintype V]

@[simp]
theorem vertexBoundary_univ : G.vertexBoundary univ = ∅ := by
  ext w
  simp

/-- The exterior vertex boundary of the far side `(S ∪ G.vertexBoundary S)ᶜ` lies inside
`G.vertexBoundary S`. -/
theorem vertexBoundary_compl_union_subset (S : Finset V) :
    G.vertexBoundary (S ∪ G.vertexBoundary S)ᶜ ⊆ G.vertexBoundary S := by
  intro w hw
  obtain ⟨hw', z, hz, hzw⟩ := mem_vertexBoundary.1 hw
  have hzS : z ∉ S := fun h ↦ mem_compl.1 hz (mem_union_left _ h)
  have hzB : z ∉ G.vertexBoundary S := fun h ↦ mem_compl.1 hz (mem_union_right _ h)
  have hwU : w ∈ S ∪ G.vertexBoundary S := by
    by_contra h
    exact hw' (mem_compl.2 h)
  rcases mem_union.1 hwU with hwS | hwB
  · exact (hzB (mem_vertexBoundary.2 ⟨hzS, w, hwS, hzw.symm⟩)).elim
  · exact hwB

end Fintype

end SimpleGraph
