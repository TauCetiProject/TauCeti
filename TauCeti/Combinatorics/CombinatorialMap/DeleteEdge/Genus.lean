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

* `totalGenus_deleteEdge_bounds` bounds the drop in total genus by one for every edge.
* `totalGenus_deleteEdge` gives equality between different faces.
-/

public section

namespace TauCeti.CombinatorialMap

variable {D : Type*} [Finite D] {M : CombinatorialMap D} {r : D}

/-- Deleting an edge between different faces preserves total genus. -/
theorem totalGenus_deleteEdge (hr : M.faceOf r ≠ M.faceOf (M.α r)) :
    (M.deleteEdge r).totalGenus = M.totalGenus := by
  have h := (M.deleteEdge r).two_mul_totalGenus
  have := M.two_mul_totalGenus
  by_cases hv : ∃ d : ({r, M.α r}ᶜ : Set D), M.vertexOf d = M.vertexOf r
  · rw [card_connectedComponent_deleteEdge hr hv, eulerChar_deleteEdge hr hv] at h
    omega
  obtain ⟨ha, hb⟩ := σ_exchange_of_not_exists_vertexOf_eq hr hv
  have hc := card_connectedComponent_deleteEdge_add_one_of_σ_mem (M := M) (r := r)
    (.inr ha) (.inl hb)
  have he := eulerChar_deleteEdge_add_two_of_σ_exchange ha hb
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

/-- Deleting an edge lowers the total genus by at most one and never raises it. -/
theorem totalGenus_deleteEdge_bounds (M : CombinatorialMap D) (r : D) :
    (M.deleteEdge r).totalGenus ≤ M.totalGenus ∧
      M.totalGenus ≤ (M.deleteEdge r).totalGenus + 1 := by
  by_cases hr : M.faceOf r = M.faceOf (M.α r)
  · exact totalGenus_deleteEdge_bounds_of_faceOf_eq hr
  rw [totalGenus_deleteEdge hr]
  omega

end TauCeti.CombinatorialMap
