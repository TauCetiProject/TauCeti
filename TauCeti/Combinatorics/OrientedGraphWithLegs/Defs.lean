/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Filter.TendstoCofinite
public import TauCeti.Combinatorics.Graph.OfEndpoints
import Mathlib.Data.Set.Finite.Lattice

/-!
# Oriented graphs with legs

`OrientedGraphWithLegs` records vertices and edges, with two ordered endpoints for each
relatively compact edge and one marked endpoint for each leg. The optional endpoints
`src?` and `tgt?` give a uniform interface for both kinds of edge.
`LocallyFinite` bounds all incident edges at each vertex, including loops and legs.
`LocallyFiniteNonLoop` bounds the non-loop edges incident to each vertex; with finitely many
vertices it leaves only finitely many legs (`LocallyFiniteNonLoop.finite_compactEdges_compl`).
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

/-- A leg meets precisely its marked vertex, regardless of its orientation. -/
theorem leg_incident_iff (e : (↑G.compactEdgesᶜ : Type _)) (v : G.Vertex) :
    (G.src? e = some v ∨ G.tgt? e = some v) ↔
      (G.legEndpoint e).elim id id = v := by
  rw [src?_leg, tgt?_leg]
  cases G.legEndpoint e <;> simp

/-- An edge is relatively compact exactly when it has both an origin and an end; a leg has only
one of the two. -/
theorem mem_compactEdges_iff_isSome {e : G.Edge} :
    e ∈ G.compactEdges ↔ (G.src? e).isSome ∧ (G.tgt? e).isSome := by
  by_cases he : e ∈ G.compactEdges
  · simp [he]
  · rw [src?_of_notMem _ he, tgt?_of_notMem _ he]
    cases G.legEndpoint ⟨e, he⟩ <;> simp [he]

/-- Each vertex meets finitely many non-loop edges, including legs. -/
def LocallyFiniteNonLoop : Prop :=
  ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite

/-- Non-loop local finiteness means finite incidence at every vertex, ignoring loops.
This is not a simp lemma: routine simplification should preserve the named predicate. -/
theorem locallyFiniteNonLoop_iff :
    G.LocallyFiniteNonLoop ↔
      ∀ v, {e | G.src? e ≠ G.tgt? e ∧ (G.src? e = some v ∨ G.tgt? e = some v)}.Finite :=
  Iff.rfl

/-- Each vertex meets only finitely many edges, including loops and legs. -/
def LocallyFinite : Prop :=
  ∀ v, {e | G.src? e = some v ∨ G.tgt? e = some v}.Finite

theorem locallyFinite_iff :
    G.LocallyFinite ↔ ∀ v, {e | G.src? e = some v ∨ G.tgt? e = some v}.Finite := Iff.rfl

/-- Local finiteness still holds when loops are discarded. -/
theorem LocallyFinite.locallyFiniteNonLoop {G : OrientedGraphWithLegs}
    (h : G.LocallyFinite) : G.LocallyFiniteNonLoop :=
  G.locallyFiniteNonLoop_iff.mpr fun v ↦ (h v).subset fun _ he ↦ he.2

/-- Only finitely many compact edges end at any given vertex. -/
theorem LocallyFinite.tendstoCofinite_tgt {G : OrientedGraphWithLegs} (h : G.LocallyFinite) :
    Filter.TendstoCofinite G.tgt := by
  refine (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr fun v ↦
    ((G.locallyFinite_iff.mp h v).preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  exact Or.inr ((G.tgt?_of_mem e.property).trans (congrArg some he))

/-- A graph with legs, finitely many vertices and finitely many non-loop edges at each vertex has
finitely many legs: each leg is a non-loop edge at its marked endpoint. -/
theorem LocallyFiniteNonLoop.finite_compactEdges_compl {G : OrientedGraphWithLegs}
    [Finite G.Vertex] (h : G.LocallyFiniteNonLoop) : G.compactEdgesᶜ.Finite := by
  refine (Set.finite_iUnion fun v ↦ G.locallyFiniteNonLoop_iff.mp h v).subset fun e he ↦ ?_
  rw [Set.mem_iUnion]
  rcases hv : G.legEndpoint ⟨e, he⟩ with v | v <;>
    exact ⟨v, by simp [G.src?_of_notMem he, G.tgt?_of_notMem he, hv]⟩

/-- The multigraph on all vertices whose edges are the relatively compact edges, each joining its
origin and its end. Legs are discarded; loops and parallel edges remain distinct edges. -/
def compactGraph : Graph G.Vertex G.Edge :=
  Graph.ofEndpoints G.compactEdges G.src G.tgt

@[simp]
theorem vertexSet_compactGraph : G.compactGraph.vertexSet = Set.univ :=
  Graph.vertexSet_ofEndpoints ..

@[simp]
theorem edgeSet_compactGraph : G.compactGraph.edgeSet = G.compactEdges :=
  Graph.edgeSet_ofEndpoints ..

/-- An edge of `compactGraph` joins `x` and `y` exactly when it is relatively compact and its
origin and end are `x` and `y` in some order. -/
@[simp]
theorem compactGraph_isLink (e : G.Edge) (x y : G.Vertex) :
    G.compactGraph.IsLink e x y ↔
      ∃ he : e ∈ G.compactEdges, s(G.src ⟨e, he⟩, G.tgt ⟨e, he⟩) = s(x, y) :=
  Graph.ofEndpoints_isLink ..

end OrientedGraphWithLegs

end TauCeti
