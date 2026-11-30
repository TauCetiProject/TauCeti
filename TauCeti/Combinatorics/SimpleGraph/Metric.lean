/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Graph distance: a neighbour one step closer

A vertex at positive distance from `x` is the endpoint of a shortest walk from `x`, and the
penultimate vertex of that walk is a neighbour one step closer to `x`.

## Main results

* `SimpleGraph.exists_adj_dist_add_one_eq`: a vertex at positive distance from `x` has a
  neighbour one step closer to `x`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {v x : V}

/-- A vertex at positive distance from `x` has a neighbour one step closer to `x`. -/
theorem exists_adj_dist_add_one_eq (h : G.dist x v ≠ 0) :
    ∃ u, G.Adj u v ∧ G.dist x u + 1 = G.dist x v := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero h
  have hnil : ¬p.Nil := fun hn ↦ h (by rw [← hp, hn.length_eq_zero])
  refine ⟨p.penultimate, p.adj_penultimate hnil, ?_⟩
  have h1 : G.dist x p.penultimate ≤ p.length - 1 := p.length_dropLast ▸ G.dist_le p.dropLast
  have h2 := (p.adj_penultimate hnil).reachable.dist_triangle_right x
  rw [dist_eq_one_iff_adj.mpr (p.adj_penultimate hnil)] at h2
  omega

end SimpleGraph
