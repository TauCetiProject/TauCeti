/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Basic

/-!
# The multigraph of a family of edges with given endpoints

Given a set `S` of edges and two endpoint maps `src tgt : S → V`, `Graph.ofEndpoints S src tgt`
is the multigraph on all of `V` whose edges are the elements of `S`, each joining its two
endpoints. Loops and parallel edges remain distinct edges, and the orientation of each edge is
forgotten.
-/

public section

namespace Graph

variable {V E : Type*} (S : Set E) (src tgt : S → V)

/-- The multigraph on all vertices whose edges are the elements of `S`, each joining `src e` and
`tgt e`. Loops and parallel edges remain distinct edges. -/
@[expose] def ofEndpoints : Graph V E where
  vertexSet := Set.univ
  edgeSet := S
  IsLink e x y := ∃ he : e ∈ S, s(src ⟨e, he⟩, tgt ⟨e, he⟩) = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨he, hxy⟩ ↦ ⟨he, hxy.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ := fun ⟨_, hxy⟩ ⟨_, hvw⟩ ↦ by
    rcases Sym2.eq_iff.mp (hxy.symm.trans hvw) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  edge_mem_iff_exists_isLink _ := ⟨fun he ↦ ⟨_, _, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_ofEndpoints : (ofEndpoints S src tgt).vertexSet = Set.univ := (rfl)

@[simp]
theorem edgeSet_ofEndpoints : (ofEndpoints S src tgt).edgeSet = S := (rfl)

/-- An edge of `ofEndpoints S src tgt` joins `x` and `y` exactly when it lies in `S` and its two
endpoints are `x` and `y` in some order. -/
@[simp]
theorem ofEndpoints_isLink (e : E) (x y : V) :
    (ofEndpoints S src tgt).IsLink e x y ↔ ∃ he : e ∈ S, s(src ⟨e, he⟩, tgt ⟨e, he⟩) = s(x, y) :=
  Iff.rfl

end Graph
