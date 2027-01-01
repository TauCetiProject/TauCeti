/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Basic
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Analysis.Convex.Polyhedron.TangentCone
public import TauCeti.Geometry.Convex.Cone.Basis
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Tangent cones at smooth vertices

At a smooth vertex of an integral facet presentation, the active inward normals form an integral
basis. Its real dual basis gives the normalized inward edge directions. The positive tangent cone
is exactly their conic hull, and the polyhedron locally agrees with its translate by the vertex.
In particular, this cone is simplicial. These are the corner coordinates used in local models of
symplectic toric manifolds.

Near any point `x` of a finite facet polyhedron, the polyhedron is cut out by the inequalities
active at `x` (`TauCeti.Toric.eventually_mem_facetPolyhedron_iff`); this needs no smoothness.

The results at a single vertex require the point to lie in the polyhedron: the existing
`IsSmoothVertex` predicate only tests the active normals. No compactness or Delzant hypothesis on
the whole presentation is needed for them. Empty bases in rank zero are included.

The edge basis is the dual basis `TauCeti.Toric.IsIntegralLattice.dualBasis` of the lattice basis
formed by the active normals.

A smooth vertex of a presentation with integer support constants is a lattice point: it is the
real extension of an integral character (`TauCeti.Toric.IsSmoothVertex.exists_realCharacter_eq`).

A Delzant polytope has finitely many vertices, all smooth, so some `x ∈ V` lies on no edge
hyperplane: no edge vector at any vertex vanishes on `x`
(`TauCeti.Toric.IsDelzant.exists_forall_edgeBasis_apply_ne_zero`). For such a direction, a
vertex at which every edge increases it is its unique minimum on the polyhedron
(`TauCeti.Toric.IsSmoothVertex.eq_or_apply_lt_apply`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Springer, 2001, Section 28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian Tⁿ-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti.Toric

variable {ι N V : Type*} [Finite ι] [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {x : StrongDual ℝ V}

/-- **The corners of a facet polyhedron.** Near a point `x` of the facet polyhedron of a finite
presentation, the polyhedron is cut out by the inequalities active at `x`. -/
theorem eventually_mem_facetPolyhedron_iff (hx : x ∈ facetPolyhedron i u c) :
    ∀ᶠ y in 𝓝 x, y ∈ facetPolyhedron i u c ↔
      ∀ n ∈ u '' activeSet (facetPairing i u) c x, x (i n) ≤ y (i n) := by
  rw [facetPolyhedron_eq_polyhedron] at hx
  filter_upwards [eventually_mem_polyhedron_iff (continuous_facetPairing _ _) hx] with y hy
  rw [facetPolyhedron_eq_polyhedron, hy, forall_mem_image]
  refine forall₂_congr fun j _ ↦ ?_
  rw [map_sub, sub_nonneg, facetPairing_apply, facetPairing_apply]

namespace IsSmoothVertex

/-- The inward edge basis at a smooth vertex, dual to the real basis of active inward normals.
The normalization pairs an edge with its corresponding normal to `1`. -/
def edgeBasis (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i) :
    Module.Basis (activeSet (facetPairing i u) c x) ℝ (StrongDual ℝ V) :=
  hi.dualBasis hx.basis

/-- The edge basis is the lattice dual basis of the active normals. -/
theorem edgeBasis_eq_dualBasis (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i) :
    hx.edgeBasis hi = hi.dualBasis hx.basis := by
  rw [edgeBasis]

omit [Finite ι] in
/-- A point on every facet through a smooth vertex `x` of a presentation in an integral lattice is
`x`: the normals of these facets form a basis. -/
theorem eq_of_forall_apply_eq (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    {y : StrongDual ℝ V} (h : ∀ j ∈ activeSet (facetPairing i u) c x, y (i (u j)) = c j) :
    y = x := by
  refine ContinuousLinearMap.coe_injective ((hi.isBaseChange.basis hx.basis).ext fun j ↦ ?_)
  have hB : hi.isBaseChange.basis hx.basis j = i (u j) := by
    simpa [hx.basis_apply] using hi.isBaseChange.basis_apply hx.basis j
  have hj := j.property
  rw [mem_activeSet, facetPairing_apply] at hj
  simp only [ContinuousLinearMap.coe_coe, hB, h j j.property, hj]

omit [Finite ι] in
/-- **Smooth vertices with integral support constants are lattice points.** At a smooth vertex
`x` of a facet presentation with integer support constants `k j`, the normals of the facets
through `x` form a basis of the lattice `N` and `x` takes the integer value `k j` on each of them,
so `x` is the real extension of an integral character. -/
theorem exists_realCharacter_eq {k : ι → ℤ} (hx : IsSmoothVertex i u (fun j ↦ (k j : ℝ)) x)
    (hi : IsIntegralLattice i) : ∃ m : N →+ ℤ, hi.realCharacter m = x := by
  classical
  have := hi.finite
  have := Module.Finite.finite_basis hx.basis
  have := Fintype.ofFinite (activeSet (facetPairing i u) (fun j ↦ (k j : ℝ)) x)
  refine hi.exists_realCharacter_eq_iff.2 fun n ↦ ⟨∑ j, hx.basis.repr n j * k j, ?_⟩
  conv_lhs => rw [← hx.basis.sum_repr n]
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_zsmul, hx.basis_apply, zsmul_eq_mul,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mem_activeSet_facetPairing.1 j.property]

/-- The edge coordinates of a covector are its values on the active normals. -/
@[simp]
theorem edgeBasis_repr (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    (v : StrongDual ℝ V) (j : activeSet (facetPairing i u) c x) :
    (hx.edgeBasis hi).repr v j = v (i (u j)) := by
  rw [edgeBasis, IsIntegralLattice.dualBasis_repr, hx.basis_apply j]

/-- The covector with prescribed edge coordinates takes the prescribed values on the active
normals. -/
theorem edgeBasis_equivFun_symm_apply (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    (f : activeSet (facetPairing i u) c x → ℝ) (j : activeSet (facetPairing i u) c x) :
    (hx.edgeBasis hi).equivFun.symm f (i (u j)) = f j := by
  rw [← hx.edgeBasis_repr hi, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Edges and active normals pair as dual bases. -/
@[simp]
theorem edgeBasis_apply (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    [DecidableEq (activeSet (facetPairing i u) c x)]
    (j k : activeSet (facetPairing i u) c x) :
    hx.edgeBasis hi j (i (u k)) = (if j = k then 1 else 0 : ℝ) := by
  classical
  rw [← hx.edgeBasis_repr hi, Module.Basis.repr_self_apply]

/-- **Edge vectors are determined by their pairings with the active normals**: a covector is the
edge vector `ε_j` exactly when it takes the value `1` on the active normal of `j` and `0` on the
other active normals. -/
theorem eq_edgeBasis_iff (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    [DecidableEq (activeSet (facetPairing i u) c x)] (j : activeSet (facetPairing i u) c x)
    (w : StrongDual ℝ V) :
    w = hx.edgeBasis hi j ↔
      ∀ k : activeSet (facetPairing i u) c x, w (i (u k)) = if j = k then 1 else 0 := by
  refine ⟨fun h k ↦ h ▸ hx.edgeBasis_apply hi j k, fun h ↦ (hx.edgeBasis hi).ext_elem fun k ↦ ?_⟩
  rw [hx.edgeBasis_repr, hx.edgeBasis_repr, h, edgeBasis_apply]

/-- The conic hull of the edge basis is the set of covectors nonnegative on all active normals.
Thus its coefficients are read directly from the facet inequalities. -/
theorem mem_hull_range_edgeBasis_iff (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    (v : StrongDual ℝ V) :
    v ∈ PointedCone.hull ℝ (range (hx.edgeBasis hi)) ↔
      ∀ j ∈ activeSet (facetPairing i u) c x, 0 ≤ v (i (u j)) := by
  simp only [Module.Basis.mem_pointedCone_hull_range_iff, hx.edgeBasis_repr hi,
    Subtype.forall]

/-- The positive tangent cone at a feasible smooth vertex is generated by its inward edge basis.
This identifies the actual tangent cone, including its signs, with the simplicial corner model. -/
theorem posTangentConeAt_eq_hull (hx : IsSmoothVertex i u c x) (hi : IsIntegralLattice i)
    (hxP : x ∈ facetPolyhedron i u c) :
    posTangentConeAt (facetPolyhedron i u c) x =
      (PointedCone.hull ℝ (range (hx.edgeBasis hi)) : Set (StrongDual ℝ V)) := by
  rw [facetPolyhedron_eq_polyhedron] at hxP ⊢
  rw [posTangentConeAt_polyhedron (continuous_facetPairing i u) hxP]
  ext v
  simpa only [mem_ofPred_eq, facetPairing_apply, SetLike.mem_coe] using
    (hx.mem_hull_range_edgeBasis_iff hi v).symm

/-- Near a feasible smooth vertex, membership in the polyhedron is membership in the translated
edge cone. This is a local equality of sets, rather than just an equality of tangent cones. -/
theorem eventually_mem_facetPolyhedron_iff (hx : IsSmoothVertex i u c x)
    (hi : IsIntegralLattice i) (hxP : x ∈ facetPolyhedron i u c) :
    ∀ᶠ y in 𝓝 x, y ∈ facetPolyhedron i u c ↔
      y - x ∈ PointedCone.hull ℝ (range (hx.edgeBasis hi)) := by
  rw [facetPolyhedron_eq_polyhedron] at hxP ⊢
  have h := eventually_mem_polyhedron_iff (continuous_facetPairing i u) hxP
  filter_upwards [h] with y hy
  simp only [facetPairing_apply] at hy
  exact hy.trans (hx.mem_hull_range_edgeBasis_iff hi (y - x)).symm

/-- **Comparing a point with a smooth vertex along a generic direction.** Let `z` be a direction on
which no edge vector at the smooth vertex `x` vanishes. If a point `y` of the polyhedron lies on
every facet `j` through `x` whose edge `ε_j` descends, `ε_j(z) < 0`, then `y = x` or
`⟨x, z⟩ < ⟨y, z⟩`. In particular a vertex at which every edge ascends is the unique minimum of
`⟨·, z⟩` on the polyhedron. -/
theorem eq_or_apply_lt_apply {y : StrongDual ℝ V} (hx : IsSmoothVertex i u c x)
    (hi : IsIntegralLattice i) {z : V} (hz : ∀ j, hx.edgeBasis hi j z ≠ 0)
    (hy : y ∈ facetPolyhedron i u c)
    (hdesc : ∀ j, hx.edgeBasis hi j z < 0 → (j : ι) ∈ activeSet (facetPairing i u) c y) :
    y = x ∨ x z < y z := by
  classical
  have := Fintype.ofFinite (activeSet (facetPairing i u) c x)
  set b := hx.edgeBasis hi
  -- The coordinates of `y - x` in the edge basis are `⟨y, u j⟩ - c j ≥ 0`, and vanish on the
  -- descending edges, so every term of `⟨y - x, z⟩ = ∑ j, (⟨y, u j⟩ - c j) ε_j(z)` is `≥ 0`.
  have hrepr (j) : b.repr (y - x) j = y (i (u j)) - c j := by
    rw [hx.edgeBasis_repr, sub_apply, mem_activeSet_facetPairing.1 j.property]
  have hsum : (y - x) z = ∑ j, b.repr (y - x) j * b j z := by
    conv_lhs => rw [← b.sum_repr (y - x)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm (j) : 0 ≤ b.repr (y - x) j * b j z := by
    rcases (hz j).lt_or_gt with hj | hj
    · rw [hrepr, mem_activeSet_facetPairing.1 (hdesc j hj), sub_self, zero_mul]
    · exact mul_nonneg (by rw [hrepr]; exact sub_nonneg.2 (mem_facetPolyhedron.1 hy j)) hj.le
  rcases (Finset.sum_nonneg fun j _ ↦ hterm j).lt_or_eq with hlt | heq
  · rw [← hsum, sub_apply, sub_pos] at hlt
    exact Or.inr hlt
  · -- If the sum vanishes, so does every coordinate of `y - x`.
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).1 heq.symm
    refine Or.inl (sub_eq_zero.1 (b.repr.injective (Finsupp.ext fun j ↦ ?_)))
    rw [map_zero, zero_apply]
    exact (mul_eq_zero.1 (hzero j (Finset.mem_univ _))).resolve_right (hz j)

end IsSmoothVertex

namespace IsDelzant

/-- **Generic directions exist.** Some `x ∈ V` lies on no edge hyperplane: no edge vector at any
vertex of a Delzant polytope vanishes on `x`. -/
theorem exists_forall_edgeBasis_apply_ne_zero (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) :
    ∃ x : V, ∀ v (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) k,
      (hΔ.isSmoothVertex v hv).edgeBasis hi k x ≠ 0 := by
  have := finite_extremePoints_facetPolyhedron (i := i) (u := u) (c := c) |>.to_subtype
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun e : Σ v : (facetPolyhedron i u c).extremePoints ℝ,
        activeSet (facetPairing i u) c v.val ↦
      ((hΔ.isSmoothVertex e.1.val e.1.property).edgeBasis hi e.2).toLinearMap)
    fun e ↦ by
      by_contra! h
      exact (hΔ.isSmoothVertex e.1.val e.1.property).edgeBasis hi |>.ne_zero e.2 <|
        ContinuousLinearMap.ext h
  exact ⟨x, fun v hv k ↦ hx ⟨⟨v, hv⟩, k⟩⟩

end IsDelzant

end TauCeti.Toric
