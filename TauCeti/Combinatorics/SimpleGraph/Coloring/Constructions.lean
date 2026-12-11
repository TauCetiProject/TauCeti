/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Constructions of colourings

An extension rule for colourings: an independent set can take one new colour. If a set `s` of
vertices is independent and the subgraph induced on its complement is `k`-colourable, then the
graph is `(k + 1)`-colourable (`SimpleGraph.IsIndepSet.colorable_succ`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- If a set `s` of vertices is independent and the subgraph induced on its complement can be
coloured with `k` colours, then the graph can be coloured with `k + 1` colours: the vertices of
`s` take the new colour. -/
theorem IsIndepSet.colorable_succ {s : Set V} (hs : G.IsIndepSet s)
    (h : (G.induce sᶜ).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := h
  let f : V → Option (Fin k) := fun v ↦ if hv : v ∈ s then none else some (c ⟨v, hv⟩)
  refine (Coloring.mk f fun {u v} huv ↦ ?_).colorable.mono (by simp)
  simp only [f]
  split_ifs with hu hv hv
  · exact (hs hu hv huv.ne huv).elim
  · exact (Option.some_ne_none _).symm
  · exact Option.some_ne_none _
  · exact fun h ↦ c.valid (induce_adj.2 huv) (Option.some.inj h)

end SimpleGraph
