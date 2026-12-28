/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Segment

/-!
# Connectedness of the Sierpiński gasket

Each edge of a level graph gives a straight segment in the gasket
(`segment_subset_of_mem_edges`). Consequently any two vertices, even from different
levels, can be joined by a path in the gasket (`joinedIn_of_mem_vertexSet`).
The path component containing the corners is therefore dense, which gives
`isConnected_of_isAttractor`, the connectedness hypothesis of Kigami's harmonic calculus.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc.
  335 (1993), 721–755, §2 and Example 8.2.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {x y : Plane}

/-- The entire closed segment of each level edge lies in the gasket. -/
theorem segment_subset_of_mem_edges (hK : sierpinskiIFS.IsAttractor K) {m : ℕ}
    (h : s(x, y) ∈ edges m) : segment ℝ x y ⊆ K := by
  obtain ⟨w, i, he⟩ := mem_edges.mp h
  have hs : segment ℝ (sierpinskiIFS.wordMap (List.ofFn w) (corner i))
      (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) ⊆ K := by
    rw [sierpinskiIFS_eq_midpointIFS] at hK ⊢
    rw [← affineSegment_eq_segment]
    exact (hK.affineSegment_subset_wordMap_image _ _ _).trans (hK.wordMap_image_subset _)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · rwa [segment_symm]

/-- Any two vertices can be joined inside the gasket, regardless of their levels. -/
theorem joinedIn_of_mem_vertexSet (hK : sierpinskiIFS.IsAttractor K)
    (hx : x ∈ vertexSet) (hy : y ∈ vertexSet) : JoinedIn K x y := by
  obtain ⟨m, hm⟩ := mem_vertexSet.mp hx
  obtain ⟨n, hn⟩ := mem_vertexSet.mp hy
  have join (u v : ↥(vertices (max m n))) : JoinedIn K u.val v.val := by
    have hr := (connected_levelGraph (max m n)).preconnected u v
    rw [SimpleGraph.reachable_eq_reflTransGen] at hr
    induction hr with
    | refl =>
      exact JoinedIn.refl (vertexSet_subset_of_isAttractor hK
        (vertices_subset_vertexSet _ u.property))
    | tail _ hadj ih =>
      exact ih.trans (.of_segment_subset (segment_subset_of_mem_edges hK (levelGraph_adj.mp hadj)))
  exact join ⟨x, monotone_vertices (le_max_left m n) hm⟩
    ⟨y, monotone_vertices (le_max_right m n) hn⟩

/-- The attractor of the Sierpiński system is connected. -/
theorem isConnected_of_isAttractor (hK : sierpinskiIFS.IsAttractor K) : IsConnected K := by
  have h₀ : corner 0 ∈ vertexSet := vertices_subset_vertexSet 0 (corner_mem_vertices 0 0)
  have hd : vertexSet ⊆ pathComponentIn K (corner 0) :=
    fun _ hx ↦ joinedIn_of_mem_vertexSet hK h₀ hx
  have hc := isPathConnected_pathComponentIn (corner_mem_of_isAttractor hK 0)
  exact hc.isConnected.subset_closure
    pathComponentIn_subset ((closure_vertexSet hK).ge.trans (closure_mono hd))

end TauCeti.SierpinskiGasket
