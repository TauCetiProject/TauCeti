/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Distance
public import TauCeti.Combinatorics.CombinatorialMap.Opening.Invariants

/-!
# Local minima of the distances to a vertex

Label the darts of a combinatorial map by the distances to a vertex `v`
(`TauCeti.CombinatorialMap.distLabel`). This file finds the local minima of these labels, in the
sense of `TauCeti.CombinatorialMap.IsLocalMinVertex`. By the results of
`TauCeti.Combinatorics.CombinatorialMap.Opening.Invariants`, they describe the vertices and the
faces of the opening of a finite connected bipartite quadrangulation, of any genus, labelled by the
distances to `v`.

## Main statements

* `TauCeti.CombinatorialMap.isLocalMinVertex_distLabel_iff`: a map labelled by the distances to `v`
  has no local minimum other than `v`, and `v` is one iff no edge joins `v` to itself.
* `TauCeti.CombinatorialMap.IsBipartite.isLocalMinVertex_distLabel_iff`: in a bipartite map, the
  only local minimum is `v`.
-/

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {Q : CombinatorialMap D}

/-- In a map labelled by the distances to `v`, the only possible local minimum is `v`, and `v` is a
local minimum iff no edge joins `v` to itself. If the map is not connected, then the labels are `0`
outside the component of `v`, so there is no local minimum there. -/
theorem isLocalMinVertex_distLabel_iff {u v : Q.Vertex} :
    Q.IsLocalMinVertex (Q.distLabel v) u ↔
      u = v ∧ ∀ d, Q.vertexOf d = v → Q.vertexOf (Q.α d) ≠ v := by
  constructor
  · intro h
    obtain rfl : u = v := by
      obtain ⟨x, rfl⟩ := Q.vertexOf_surjective u
      by_contra hx
      by_cases hr : Q.graph.Reachable (Q.vertexOf x) v
      · obtain ⟨y, hyx, hy⟩ := hr.exists_distLabel_α_lt hx
        have := (mem_openingDarts_iff _ _ _).1 (h.mem_openingDarts hyx)
        omega
      · have hr' : ¬ Q.graph.Reachable (Q.vertexOf (Q.α x)) v :=
          fun h' ↦ hr ((Q.reachable_vertexOf_α x).trans h')
        have := (mem_openingDarts_iff _ _ _).1 (h.mem_openingDarts rfl)
        simp [distLabel_apply, SimpleGraph.dist_eq_zero_of_not_reachable, hr, hr'] at this
    refine ⟨rfl, fun d hd hd' ↦ ?_⟩
    have := (mem_openingDarts_iff _ _ _).1 (h.mem_openingDarts hd)
    simp [distLabel_apply, hd, hd'] at this
  · rintro ⟨rfl, h⟩
    refine isLocalMinVertex_iff.2 fun y hy ↦ ?_
    have hadj : Q.graph.Adj (Q.vertexOf (Q.α y)) u :=
      Q.graph_adj_iff_exists_dart.2 ⟨h y hy, Q.α y, rfl, by rw [Q.α_α, hy]⟩
    rw [mem_openingDarts_iff, distLabel_apply, distLabel_apply, hy, SimpleGraph.dist_self,
      SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_zero, zero_add, Nat.cast_one]

/-- In a bipartite map labelled by the distances to `v`, the only local minimum is `v`. -/
theorem IsBipartite.isLocalMinVertex_distLabel_iff (hB : Q.IsBipartite) {u v : Q.Vertex} :
    Q.IsLocalMinVertex (Q.distLabel v) u ↔ u = v := by
  refine CombinatorialMap.isLocalMinVertex_distLabel_iff.trans (and_iff_left ?_)
  rintro d rfl
  exact hB.vertexOf_α_ne d

end CombinatorialMap

end TauCeti
