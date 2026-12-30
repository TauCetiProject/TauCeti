/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Basic

/-!
# Walks in multidigraphs

A walk in a multidigraph `G : TauCeti.MultiDigraph V E` is given by the list of its edges:
`G.IsWalk v w l` says that the edges of `l` lead, in this order, from the vertex `v` to the vertex
`w`. Parallel edges give different walks. The list determines the last vertex from the first one
(`TauCeti.MultiDigraph.IsWalk.unique`), and lists are concatenated when the first walk ends where
the second one starts (`TauCeti.MultiDigraph.isWalk_append`).

Recording a walk by its edges lets quantities indexed by the edges, such as the maps of an iterated
function system, be composed along a walk by the operations on lists.
-/

public section

namespace TauCeti.MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E)

/-- `G.IsWalk v w l` says that the list `l` of edges is a directed walk from the vertex `v` to the
vertex `w`: the first edge leaves `v`, each further edge leaves the target of the edge before it,
and the last edge ends at `w`. The empty list is the walk of length `0` from each vertex to itself.
Edges and vertices may be repeated. -/
inductive IsWalk : V → V → List E → Prop
  | nil (v : V) : IsWalk v v []
  | cons (e : E) {w : V} {l : List E} (h : IsWalk (G.tgt e) w l) : IsWalk (G.src e) w (e :: l)

variable {G} {u v w : V} {l l' : List E} {e : E}

@[simp]
theorem isWalk_nil : G.IsWalk v w [] ↔ v = w :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil v⟩

@[simp]
theorem isWalk_cons : G.IsWalk v w (e :: l) ↔ G.src e = v ∧ G.IsWalk (G.tgt e) w l :=
  ⟨fun h ↦ by cases h with | cons _ h => exact ⟨rfl, h⟩, fun ⟨h, hl⟩ ↦ h ▸ .cons e hl⟩

/-- A concatenation of two lists of edges is a walk exactly when the two lists are walks that meet
at a vertex. -/
theorem isWalk_append : G.IsWalk v w (l ++ l') ↔ ∃ u, G.IsWalk v u l ∧ G.IsWalk u w l' := by
  induction l generalizing v with
  | nil => simp
  | cons e l ih => simp [ih, and_assoc]

/-- The first vertex and the edges of a walk determine its last vertex. -/
theorem IsWalk.unique (h : G.IsWalk v u l) (h' : G.IsWalk v w l) : u = w := by
  induction h with
  | nil v => exact isWalk_nil.1 h'
  | cons e _ ih => exact ih (isWalk_cons.1 h').2

end TauCeti.MultiDigraph
