/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Component

/-!
# Total genus after edge deletion

Only the component containing the deleted edge can split or vanish. Its surviving
components are represented by the next darts at the two ends of the edge, when present.
Counting these components accounts for the disappearance of degree-one vertices in
Euler's formula, including when a whole single-edge component is lost.

* `totalGenus_deleteEdge_bounds` bounds the drop in total genus by one for a non-loop.
* `totalGenus_deleteEdge` gives equality between different faces when the initial vertex
  survives.
-/

public section

open Set

namespace TauCeti.CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D} {r : D}

/-- Deleting an edge between different faces preserves total genus if the vertex
of the chosen dart survives. This includes every non-loop between different faces. -/
theorem totalGenus_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r))
    (hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r) :
    (M.deleteEdge r).totalGenus = M.totalGenus := by
  have h := (M.deleteEdge r).two_mul_totalGenus
  rw [card_connectedComponent_deleteEdge hr hv, eulerChar_deleteEdge hr hv] at h
  have := M.two_mul_totalGenus
  omega

/-- Deletion within a single face preserves total genus or lowers it by one. -/
theorem totalGenus_deleteEdge_bounds_of_faceOf_eq (hr : M.faceOf r = M.faceOf (M.α r)) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  classical
  have hc := card_connectedComponent_deleteEdge_bounds hr
  have he := eulerChar_deleteEdge_add hr
  have := M.two_mul_totalGenus
  have := (M.deleteEdge r).two_mul_totalGenus
  split_ifs at hc he <;> omega

/-- Deleting a non-loop lowers the total genus by at most one and never raises it. -/
theorem totalGenus_deleteEdge_bounds (hv : M.vertexOf r ≠ M.vertexOf (M.α r)) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · exact totalGenus_deleteEdge_bounds_of_faceOf_eq hr
  have hs := σ_mem_compl_pair_of_faceOf_ne hr hv
  rw [totalGenus_deleteEdge hr ⟨⟨_, hs⟩, M.vertexOf_σ r⟩]
  omega

end TauCeti.CombinatorialMap
