/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Minimax
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Examples of minimum spanning forests

These examples exercise the comparison of the largest edge weights of spanning forests,
`SimpleGraph.IsMinSpanningForest.exists_le_of_mem_edgeSet`.

In the triangle with edge weights `1, 2, 2`, the spanning tree with the two edges of weight `2`
minimizes the largest edge weight among the spanning trees, but it is not a minimum spanning tree.
So this property does not characterize minimum spanning forests.
-/

public section

open SimpleGraph

namespace TauCeti.Examples.MinSpanningForest

-- Each edge of a minimum spanning forest weighs at most as much as some edge of any other
-- spanning forest.
example {V R : Type*} [Finite V] [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {F F' G : SimpleGraph V} {w : Sym2 V → R} (hF : IsMinSpanningForest w F G)
    (hF' : F'.IsSpanningForest G) {f : Sym2 V} (hf : f ∈ F.edgeSet) :
    ∃ g ∈ F'.edgeSet, w f ≤ w g :=
  hF.exists_le_of_mem_edgeSet hF'.le hF'.reachable_eq hf

/-- The weights `1, 2, 2` on the edges of the triangle: the edge joining `0` and `1` has
weight `1`. -/
def triangleWeight (e : Sym2 (Fin 3)) : ℕ := if e = s(0, 1) then 1 else 2

/-- The edge joining `0` and `1` has weight `1`, and every other pair has weight `2`. -/
theorem triangleWeight_apply (e : Sym2 (Fin 3)) :
    triangleWeight e = if e = s(0, 1) then 1 else 2 := (rfl)

-- The star with centre `2` has two edges of weight `2`.
example : (starGraph (2 : Fin 3)).IsSpanningForest ⊤ :=
  connected_top.isSpanningForest_iff_le_and_isTree.mpr ⟨le_top, isTree_starGraph 2⟩

-- Each of its edges weighs at most as much as some edge of any spanning tree, since the vertex `2`
-- has a neighbour in the tree.
example {H : SimpleGraph (Fin 3)} (hH : H.IsSpanningForest ⊤) (f : Sym2 (Fin 3)) :
    ∃ g ∈ H.edgeSet, triangleWeight f ≤ triangleWeight g := by
  obtain ⟨u, hu⟩ :=
    (hH.isTree connected_top).connected.preconnected.exists_adj_of_nontrivial 2
  have hle : ∀ (f : Sym2 (Fin 3)) (u : Fin 3), triangleWeight f ≤ triangleWeight s(2, u) := by
    decide
  exact ⟨s(2, u), hu, hle f u⟩

-- It is not a minimum spanning tree: its path from `0` to `1` has edges heavier than the edge
-- joining `0` and `1`.
example : ¬IsMinSpanningForest triangleWeight (starGraph 2) ⊤ := by
  intro h
  have h02 : (starGraph (2 : Fin 3)).Adj 0 2 := by simp
  have h21 : (starGraph (2 : Fin 3)).Adj 2 1 := by simp
  have hle := h.le_of_mem_path (u := 0) (v := 1) (by simp) (p := .cons h02 h21.toWalk)
    (by simp) (f := s(0, 2)) (by simp)
  exact absurd hle (by decide)

end TauCeti.Examples.MinSpanningForest
