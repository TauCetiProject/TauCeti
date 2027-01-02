/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space

/-!
# The hat functions of the vertices of a mesh

The hat function of a vertex `z` of a simplicial mesh is the continuous piecewise affine function
with value one at `z` and zero at the other vertices. The hat functions are nonnegative and sum to
one on the mesh region, and the one of `z` vanishes on every cell and on every facet that does not
contain `z`. They localize the residual of a finite element function to the stars of the vertices.

The vertices are the global Lagrange nodes of degree one.

## Main definitions

* `TauCeti.SimplicialMesh.vertexHat`: the hat function of a vertex.

## Main results

* `TauCeti.SimplicialMesh.vertexHat_nonneg` and `TauCeti.SimplicialMesh.sum_vertexHat`: the hat
  functions form a partition of unity.
* `TauCeti.SimplicialMesh.vertexHat_eq_zero_of_mem_cell`,
  `TauCeti.SimplicialMesh.vertexHat_eq_zero_of_mem_faceOpposite` and
  `TauCeti.SimplicialMesh.eqOn_vertexHat_frontier`: where they vanish.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Proposition 19.4 (the global shape functions of the Lagrange element).
-/

public section

noncomputable section

open Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)

open scoped Classical in
/-- The hat function of a vertex `z` of the mesh: the continuous piecewise affine function that is
one at `z` and zero at every other vertex. -/
def vertexHat (z : M.globalNodes 1) : M.lagrangeSpace 1 :=
  (M.lagrangeNodesEquiv 1 one_pos).symm (Pi.single z 1)

open scoped Classical in
/-- The hat function of `z` is the function with the nodal values of `Pi.single z 1`. -/
theorem vertexHat_def (z : M.globalNodes 1) :
    M.vertexHat z = (M.lagrangeNodesEquiv 1 one_pos).symm (Pi.single z 1) :=
  (rfl)

open scoped Classical in
/-- The nodal values of a hat function. -/
@[simp]
theorem vertexHat_apply (z w : M.globalNodes 1) :
    (M.vertexHat z : E → ℝ) w = if w = z then 1 else 0 := by
  rw [vertexHat, lagrangeNodesEquiv_symm_apply, Pi.single_apply]

variable {M}

/-- A hat function vanishes on every face of a cell that does not contain its vertex. -/
private theorem vertexHat_eqOn_convexHull {z : M.globalNodes 1} (i : Fin M.numCells) {t : Set E}
    (ht : t ⊆ range (M.cell i).points) (hz : (z : E) ∉ convexHull ℝ t) :
    EqOn (M.vertexHat z : E → ℝ) 0 (convexHull ℝ t) :=
  M.eqOn_convexHull_of_eqOn_globalNodes one_pos (M.vertexHat z).property
    (M.lagrangeSpace 1).zero_mem i ht fun x hx ↦ by
      classical
      refine (M.vertexHat_apply z ⟨x, hx.1⟩).trans (ite_eq_right ?_)
      rintro rfl
      exact hz hx.2

/-- The hat function of `z` vanishes on the cells that do not contain `z`. -/
theorem vertexHat_eq_zero_of_mem_cell {z : M.globalNodes 1} {i : Fin M.numCells}
    (hz : (z : E) ∉ (M.cell i).closedInterior) {x : E} (hx : x ∈ (M.cell i).closedInterior) :
    (M.vertexHat z : E → ℝ) x = 0 := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior] at hz hx
  exact vertexHat_eqOn_convexHull i subset_rfl hz hx

/-- The hat function of `z` vanishes on the facets that do not contain `z`. -/
theorem vertexHat_eq_zero_of_mem_faceOpposite [NeZero d] {z : M.globalNodes 1}
    {i : Fin M.numCells} {a : Fin (d + 1)}
    (hz : (z : E) ∉ ((M.cell i).faceOpposite a).closedInterior) {x : E}
    (hx : x ∈ ((M.cell i).faceOpposite a).closedInterior) : (M.vertexHat z : E → ℝ) x = 0 := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior] at hz hx
  refine vertexHat_eqOn_convexHull i ?_ hz hx
  rw [Affine.Simplex.range_faceOpposite_points]
  exact image_subset_range _ _

/-- The hat function of a vertex in the interior of the mesh region vanishes on the frontier. -/
theorem eqOn_vertexHat_frontier {z : M.globalNodes 1} (hz : (z : E) ∉ frontier M.domain) :
    EqOn (M.vertexHat z : E → ℝ) 0 (frontier M.domain) := by
  classical
  refine (M.eqOn_frontier_iff_eqOn_globalNodes one_pos (M.vertexHat z).property
    (M.lagrangeSpace 1).zero_mem).2 fun x hx ↦ ?_
  refine (M.vertexHat_apply z ⟨x, hx.1⟩).trans (ite_eq_right ?_)
  rintro rfl
  exact hz hx.2

/-- Hat functions are nonnegative. -/
theorem vertexHat_nonneg (z : M.globalNodes 1) (x : E) : 0 ≤ (M.vertexHat z : E → ℝ) x := by
  classical
  by_cases hx : x ∈ M.domain
  · obtain ⟨i, hi⟩ := M.mem_domain.1 hx
    obtain ⟨A, hA⟩ :=
      mem_polynomialsDegLE_one_iff.1 (M.cellPolynomial 1 i (M.vertexHat z)).property
    have h := M.eqOn_cellPolynomial 1 (M.vertexHat z) i
    rw [← hA] at h
    rw [h hi]
    -- The affine function `A` is nonnegative at the vertices.
    have hc : Convex ℝ {y : E | 0 ≤ A y} := (convex_Ici (0 : ℝ)).affine_preimage A
    rw [← Affine.Simplex.convexHull_eq_closedInterior] at hi
    refine convexHull_min ?_ hc hi
    rintro _ ⟨a, rfl⟩
    have ha : (M.cell i).points a ∈ M.globalNodes 1 := M.range_node_subset_globalNodes 1 i
      ((M.cell i).range_node_one ▸ mem_range_self a)
    rw [mem_ofPred_eq, ← h ((M.cell i).point_mem_closedInterior a)]
    refine (M.vertexHat_apply z ⟨_, ha⟩).ge.trans' ?_
    split_ifs <;> norm_num
  · exact ((M.mem_lagrangeSpace_iff.1 (M.vertexHat z).property).1 hx).ge

/-- **Partition of unity.** The hat functions sum to one on the mesh region. -/
theorem sum_vertexHat [Fintype (M.globalNodes 1)] {x : E} (hx : x ∈ M.domain) :
    ∑ z, (M.vertexHat z : E → ℝ) x = 1 := by
  classical
  obtain ⟨i, hi⟩ := M.mem_domain.1 hx
  let one := M.lagrangeOfPolynomial 1
    ⟨1, mem_polynomialsDegLE_one_iff.2 ⟨AffineMap.const ℝ E 1, rfl⟩⟩
  have h1 : EqOn (one : E → ℝ) 1 M.domain := M.eqOn_lagrangeOfPolynomial 1 _
  have h := M.eqOn_convexHull_of_eqOn_globalNodes one_pos
    (∑ z, M.vertexHat z).property one.property i subset_rfl fun y hy ↦ by
      rw [h1 (M.globalNodes_subset_domain 1 one_pos hy.1)]
      simp [M.vertexHat_apply _ ⟨y, hy.1⟩]
  rw [Affine.Simplex.convexHull_eq_closedInterior] at h
  simpa [h1 hx] using h hi

/-- Hat functions are at most one. -/
theorem vertexHat_le_one (z : M.globalNodes 1) (x : E) : (M.vertexHat z : E → ℝ) x ≤ 1 := by
  by_cases hx : x ∈ M.domain
  · have := Fintype.ofFinite (M.globalNodes 1)
    rw [← sum_vertexHat hx]
    exact Finset.single_le_sum (f := fun w ↦ (M.vertexHat w : E → ℝ) x)
      (fun w _ ↦ vertexHat_nonneg w x) (Finset.mem_univ z)
  · rw [(M.mem_lagrangeSpace_iff.1 (M.vertexHat z).property).1 hx]
    exact zero_le_one

end TauCeti.SimplicialMesh
