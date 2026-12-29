/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Reflections of a graph through edges

A reflection of a graph `G` through edges is an involution `θ` of the vertices that preserves
adjacency and exchanges a set `s` of vertices, one *half* of the graph, with its complement, such
that every edge between the two halves joins a vertex to its reflection. On the discrete torus
`(ℤ/2Lℤ)^d` with `L ≥ 1`, the reflections in the hyperplanes bisecting edges have this form.

## Main declarations

* `SimpleGraph.IsEdgeReflection G θ s`: `θ` is a reflection of `G` through edges with half `s`.
* `SimpleGraph.IsEdgeReflection.compl`: `θ` is also a reflection for the complementary half.
* `SimpleGraph.IsEdgeReflection.adj_iff`: `θ` preserves and reflects adjacency.
* `SimpleGraph.IsEdgeReflection.map_ne`: `θ` has no fixed vertices.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- `G.IsEdgeReflection θ s` states that `θ` is a reflection of the graph `G` through edges, with
half `s`: an involution of the vertices that preserves adjacency, exchanges `s` with its complement,
and exchanges the two ends of every edge between `s` and its complement. -/
structure IsEdgeReflection (G : SimpleGraph V) (θ : V → V) (s : Set V) : Prop where
  /-- `θ` is an involution. -/
  involutive : Function.Involutive θ
  /-- `θ` preserves adjacency. -/
  map_adj : ∀ ⦃x y⦄, G.Adj x y → G.Adj (θ x) (θ y)
  /-- `θ` exchanges `s` with its complement. -/
  map_mem_iff : ∀ x, θ x ∈ s ↔ x ∉ s
  /-- An edge between `s` and its complement joins a vertex to its reflection. -/
  map_eq_of_adj : ∀ ⦃x y⦄, G.Adj x y → x ∈ s → y ∉ s → θ x = y

namespace IsEdgeReflection

variable {G : SimpleGraph V} {θ : V → V} {s : Set V}

/-- A reflection through edges exchanges the two halves, so it is also a reflection for the
complementary half. -/
theorem compl (h : G.IsEdgeReflection θ s) : G.IsEdgeReflection θ sᶜ where
  involutive := h.involutive
  map_adj := h.map_adj
  map_mem_iff x := by rw [Set.mem_compl_iff, Set.mem_compl_iff, h.map_mem_iff]
  map_eq_of_adj x y hxy hx hy := by
    rw [← h.map_eq_of_adj hxy.symm (Set.notMem_compl_iff.mp hy) hx, h.involutive y]

/-- A reflection through edges preserves and reflects adjacency. -/
theorem adj_iff (h : G.IsEdgeReflection θ s) {x y : V} : G.Adj (θ x) (θ y) ↔ G.Adj x y :=
  ⟨fun hxy ↦ by simpa only [h.involutive x, h.involutive y] using h.map_adj hxy,
    fun hxy ↦ h.map_adj hxy⟩

/-- A reflection through edges has no fixed vertices. -/
theorem map_ne (h : G.IsEdgeReflection θ s) (x : V) : θ x ≠ x := fun hx ↦ by
  have := h.map_mem_iff x
  rw [hx] at this
  exact iff_not_self this

end IsEdgeReflection

end SimpleGraph
