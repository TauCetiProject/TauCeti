/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Operations

/-!
# Oriented graphs with legs

`OrientedGraphWithLegs` records vertices and edges, with two ordered endpoints for each
relatively compact edge and one marked endpoint for each leg. The optional endpoints
`src?` and `tgt?` give a uniform interface for both kinds of edge.
`LocallyFiniteNonLoop` bounds the non-loop edges incident to each vertex.
`compactGraph` forgets the legs and the orientation, giving a multigraph (`Graph`) on all
vertices whose edges are the relatively compact edges.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.1.
-/

public section

namespace TauCeti

universe u v

/-- An oriented graph with legs. Each relatively compact edge has two endpoints (possibly
equal), and each leg has just one, marked as origin or end. Parallel edges are allowed. -/
structure OrientedGraphWithLegs where
  /-- The type of vertices. -/
  Vertex : Type u
  /-- The type of all edges, including legs. -/
  Edge : Type v
  /-- The set of relatively compact edges; its complement consists of the legs. -/
  compactEdges : Set Edge
  /-- The origin of each relatively compact edge. -/
  src : compactEdges → Vertex
  /-- The end of each relatively compact edge. -/
  tgt : compactEdges → Vertex
  /-- The endpoint of each leg: `Sum.inl` for an origin, `Sum.inr` for an end. -/
  legEndpoint : (↑compactEdgesᶜ : Type v) → Vertex ⊕ Vertex

namespace OrientedGraphWithLegs

open Classical in
/-- The origin of an edge, or `none` for a leg with only an end. -/
noncomputable def src? (G : OrientedGraphWithLegs) (e : G.Edge) : Option G.Vertex :=
  if h : e ∈ G.compactEdges then some (G.src ⟨e, h⟩)
  else (G.legEndpoint ⟨e, h⟩).elim some (fun _ ↦ none)

open Classical in
/-- The end of an edge, or `none` for a leg with only an origin. -/
noncomputable def tgt? (G : OrientedGraphWithLegs) (e : G.Edge) : Option G.Vertex :=
  if h : e ∈ G.compactEdges then some (G.tgt ⟨e, h⟩)
  else (G.legEndpoint ⟨e, h⟩).elim (fun _ ↦ none) some

variable (G : OrientedGraphWithLegs)

/-- On a relatively compact edge, `src?` gives the origin. -/
@[simp]
theorem src?_of_mem {e : G.Edge} (h : e ∈ G.compactEdges) : G.src? e = some (G.src ⟨e, h⟩) := by
  rw [src?, dite_eq_left h]

/-- On a relatively compact edge, `tgt?` gives the end. -/
@[simp]
theorem tgt?_of_mem {e : G.Edge} (h : e ∈ G.compactEdges) : G.tgt? e = some (G.tgt ⟨e, h⟩) := by
  rw [tgt?, dite_eq_left h]

/-- On a leg, `src?` gives the marked vertex only if it is an origin. -/
@[simp]
theorem src?_of_notMem {e : G.Edge} (h : e ∉ G.compactEdges) :
    G.src? e = (G.legEndpoint ⟨e, h⟩).elim some (fun _ ↦ none) := by
  rw [src?, dite_eq_right h]

/-- On a leg, `tgt?` gives the marked vertex only if it is an end. -/
@[simp]
theorem tgt?_of_notMem {e : G.Edge} (h : e ∉ G.compactEdges) :
    G.tgt? e = (G.legEndpoint ⟨e, h⟩).elim (fun _ ↦ none) some := by
  rw [tgt?, dite_eq_right h]

/-- For a leg subtype element, `src?` returns the marked origin, if present. -/
@[simp]
theorem src?_leg (e : (↑G.compactEdgesᶜ : Type _)) :
    G.src? e = (G.legEndpoint e).elim some (fun _ ↦ none) :=
  G.src?_of_notMem e.property

/-- For a leg subtype element, `tgt?` returns the marked end, if present. -/
@[simp]
theorem tgt?_leg (e : (↑G.compactEdgesᶜ : Type _)) :
    G.tgt? e = (G.legEndpoint e).elim (fun _ ↦ none) some :=
  G.tgt?_of_notMem e.property

/-- Each vertex meets finitely many non-loop edges, including legs. -/
def LocallyFiniteNonLoop : Prop :=
  ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite

/-- Non-loop local finiteness means finite incidence at every vertex, ignoring loops.
This is not a simp lemma: routine simplification should preserve the named predicate. -/
theorem locallyFiniteNonLoop_iff :
    G.LocallyFiniteNonLoop ↔
      ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite :=
  Iff.rfl

/-- The multigraph on all vertices whose edges are the relatively compact edges, each joining its
origin and its end. Legs are discarded; loops and parallel edges remain distinct edges. -/
def compactGraph : Graph G.Vertex G.Edge where
  vertexSet := Set.univ
  edgeSet := G.compactEdges
  IsLink e x y := ∃ he : e ∈ G.compactEdges, s(G.src ⟨e, he⟩, G.tgt ⟨e, he⟩) = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨he, hxy⟩ ↦ ⟨he, hxy.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ := fun ⟨_, hxy⟩ ⟨_, hvw⟩ ↦ by
    rcases Sym2.eq_iff.mp (hxy.symm.trans hvw) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  edge_mem_iff_exists_isLink _ := ⟨fun he ↦ ⟨_, _, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_compactGraph : G.compactGraph.vertexSet = Set.univ := (rfl)

@[simp]
theorem edgeSet_compactGraph : G.compactGraph.edgeSet = G.compactEdges := (rfl)

/-- An edge of `compactGraph` joins `x` and `y` exactly when it is relatively compact and its
origin and end are `x` and `y` in some order. -/
@[simp]
theorem compactGraph_isLink (e : G.Edge) (x y : G.Vertex) :
    G.compactGraph.IsLink e x y ↔
      ∃ he : e ∈ G.compactEdges, s(G.src ⟨e, he⟩, G.tgt ⟨e, he⟩) = s(x, y) :=
  Iff.rfl

end OrientedGraphWithLegs

end TauCeti
