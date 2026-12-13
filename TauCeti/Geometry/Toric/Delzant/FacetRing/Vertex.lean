/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Supported
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Basic

/-!
# The Stanley–Reisner ring of a polytope at its vertices

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be the polyhedron of a facet presentation with
normals `u : ι → N` in a lattice `i : N →+ V`, and let `k[D] = k[D j | j ∈ ι]` have one generator
for each facet. The Stanley–Reisner ideal `I_SR` (`TauCeti.Toric.stanleyReisnerIdeal`) is spanned
by the monomials of the nonfaces, the sets of facets with no common point in `Δ`. For a Delzant
polytope, `k[D] ⧸ I_SR` is the expected presentation of the equivariant cohomology ring
`H_T^*(M_Δ; k)` of the symplectic toric manifold of `Δ`; that comparison is not made here. This
file describes the ring `k[D] ⧸ I_SR` algebraically, by its restrictions to the vertices of `Δ`,
the images of the fixed points of the torus action.

At a vertex `v`, keep the generators `D j` of the facets through `v` and send the other generators
to zero (`MvPolynomial.restrictVars k (activeSet (facetPairing i u) c v)`). For a Delzant polytope
the facets through `v` have normals forming a basis of `N`, and the generators `D j` of these
facets are the coordinates dual to this basis, so the polynomial ring they span is a model of
the equivariant cohomology `H_T^*(pt; k)` of the fixed point over `v`. Collecting these maps over
all the vertices gives the **vertex restriction** (`TauCeti.Toric.vertexRestriction`)

`k[D] → ∏_v k[D]`, `p ↦ (p restricted to the facets through v)_v`.

The main results identify its kernel, for a compact facet polyhedron, and its image.

* **Kernel.** The vertex restriction vanishes on a polynomial exactly when the polynomial lies in
  the Stanley–Reisner ideal (`TauCeti.Toric.ker_vertexRestriction`). A monomial survives at some
  point of `Δ` exactly when its facets meet at that point, and the facets through any point of a
  compact polyhedron pass through some vertex.
* **Image.** A family `(f v)_v` is a vertex restriction exactly when each `f v` is a polynomial in
  the generators of the facets through `v`, and `f v` and `f w` agree after keeping only the
  generators of the facets through both `v` and `w`
  (`TauCeti.Toric.mem_range_vertexRestriction_iff`), when there are finitely many facets. For a
  Delzant polytope these are the piecewise polynomials on the normal fan of `Δ`, whose maximal
  cones are spanned by the normals of the facets through a vertex: in the coordinates dual to the
  normals, keeping the generators of a set of facets restricts a polynomial to the cone of their
  normals.
* Hence the Stanley–Reisner ring is the ring of these compatible families
  (`TauCeti.Toric.stanleyReisnerEquivRange`).

The linear relation `∑ j, φ (u j) D j` of a weight `φ : N →+ k` restricts at a smooth vertex to
the linear form `φ`, written in the coordinates dual to the normals of the facets through the
vertex. Every linear form in these coordinates arises from exactly one weight
(`TauCeti.Toric.IsSmoothVertex.exists_restrictVars_linearRelation_eq`,
`TauCeti.Toric.IsSmoothVertex.restrictVars_linearRelation_eq_zero_iff`): at each vertex the
linear relations restrict to the degree-two part of `H_T^*(pt; k)`.

## Main definitions

* `TauCeti.Toric.vertexRestriction i u c k`: the restrictions of `k[D]` to the vertices.
* `TauCeti.Toric.stanleyReisnerEquivRange`: the Stanley–Reisner ring of a compact facet
  polyhedron is isomorphic to the image of the vertex restriction.

## Main results

* `TauCeti.Toric.mem_stanleyReisnerIdeal_iff_forall_restrictVars`,
  `TauCeti.Toric.mem_stanleyReisnerIdeal_iff_forall_mem_extremePoints`: the Stanley–Reisner ideal
  consists of the polynomials killed, at every point of the polyhedron (equivalently, for a
  compact polyhedron, at every vertex), by keeping only the generators of the facets through that
  point.
* `TauCeti.Toric.ker_vertexRestriction`: the kernel of the vertex restriction is the
  Stanley–Reisner ideal.
* `TauCeti.Toric.mem_range_vertexRestriction_iff`: the image of the vertex restriction consists of
  the compatible families.

## References

* M. Brion, *Piecewise polynomial functions, convex polytopes and enumerative geometry*, in
  *Parameter Spaces*, Banach Center Publications 36, 1996, 25–44 (the Stanley–Reisner ring as
  piecewise polynomials on a simplicial fan).
* R. P. Stanley, *Combinatorics and Commutative Algebra*, second edition, Progress in Mathematics
  41, Birkhäuser, 1996, Chapter III.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open Set MvPolynomial

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {k : Type*} [CommRing k]

/-! ### The Stanley–Reisner ideal from the points of the polyhedron -/

/-- **The Stanley–Reisner ideal is detected at the points of the polyhedron.** A polynomial lies in
the Stanley–Reisner ideal exactly when, at every point `x` of the polyhedron, keeping only the
generators of the facets through `x` kills it. -/
theorem mem_stanleyReisnerIdeal_iff_forall_restrictVars {p : MvPolynomial ι k} :
    p ∈ stanleyReisnerIdeal i u c k ↔
      ∀ x ∈ facetPolyhedron i u c, restrictVars k (activeSet (facetPairing i u) c x) p = 0 := by
  simp only [mem_stanleyReisnerIdeal_iff, restrictVars_eq_zero_iff, isNonface_def]
  exact ⟨fun h x hx d hd ↦ h d hd x hx, fun h d hd x hx ↦ h x hx d hd⟩

/-- In a compact facet polyhedron, a set of facets is a nonface exactly when no vertex lies on all
of them. -/
theorem isNonface_iff_forall_mem_extremePoints (hc : IsCompact (facetPolyhedron i u c))
    {s : Finset ι} :
    IsNonface i u c s ↔
      ∀ v ∈ (facetPolyhedron i u c).extremePoints ℝ,
        ¬(s : Set ι) ⊆ activeSet (facetPairing i u) c v := by
  refine ⟨fun hs v hv ↦ isNonface_def.1 hs v (extremePoints_subset hv),
    fun hs ↦ isNonface_def.2 fun x hx hsx ↦ ?_⟩
  obtain ⟨v, hv, hxv⟩ := exists_mem_extremePoints_activeSet_subset hc hx
  exact hs v hv (hsx.trans hxv)

/-- **The Stanley–Reisner ideal is detected at the vertices.** For a compact facet polyhedron, a
polynomial lies in the Stanley–Reisner ideal exactly when, at every vertex `v`, keeping only the
generators of the facets through `v` kills it. -/
theorem mem_stanleyReisnerIdeal_iff_forall_mem_extremePoints
    (hc : IsCompact (facetPolyhedron i u c)) {p : MvPolynomial ι k} :
    p ∈ stanleyReisnerIdeal i u c k ↔
      ∀ v ∈ (facetPolyhedron i u c).extremePoints ℝ,
        restrictVars k (activeSet (facetPairing i u) c v) p = 0 := by
  simp only [mem_stanleyReisnerIdeal_iff, restrictVars_eq_zero_iff,
    isNonface_iff_forall_mem_extremePoints hc]
  exact ⟨fun h v hv d hd ↦ h d hd v hv, fun h d hd v hv ↦ h v hv d hd⟩

/-! ### The vertex restriction -/

variable (i u c k) in
/-- The **vertex restriction** of `k[D j | j ∈ ι]`: at each vertex `v` of the facet polyhedron, it
keeps the generators `D j` of the facets through `v` and sends the other generators to zero. For a
Delzant polytope, the generators of the facets through `v` are the coordinates dual to the basis
of normals at `v`, and this models the restriction of equivariant classes to the fixed point over
`v`. -/
def vertexRestriction :
    MvPolynomial ι k →ₐ[k] ((facetPolyhedron i u c).extremePoints ℝ → MvPolynomial ι k) :=
  AlgHom.pi fun v ↦ restrictVars k (activeSet (facetPairing i u) c v)

@[simp]
theorem vertexRestriction_apply (p : MvPolynomial ι k)
    (v : (facetPolyhedron i u c).extremePoints ℝ) :
    vertexRestriction i u c k p v = restrictVars k (activeSet (facetPairing i u) c v) p :=
  (rfl)

/-- **The kernel of the vertex restriction is the Stanley–Reisner ideal**, for a compact facet
polyhedron. -/
theorem ker_vertexRestriction (hc : IsCompact (facetPolyhedron i u c)) :
    RingHom.ker (vertexRestriction i u c k :
        MvPolynomial ι k →+* ((facetPolyhedron i u c).extremePoints ℝ → MvPolynomial ι k)) =
      stanleyReisnerIdeal i u c k := by
  ext p
  rw [RingHom.mem_ker, mem_stanleyReisnerIdeal_iff_forall_mem_extremePoints hc, funext_iff]
  simp

/-- **The image of the vertex restriction.** A family `(f v)_v` of polynomials indexed by the
vertices is a vertex restriction exactly when each `f v` is a polynomial in the generators of the
facets through `v`, and `f v` and `f w` agree after keeping only the generators of the facets
through both `v` and `w`. For a Delzant polytope these are the piecewise polynomials on the normal
fan. -/
theorem mem_range_vertexRestriction_iff [Finite ι]
    {f : (facetPolyhedron i u c).extremePoints ℝ → MvPolynomial ι k} :
    f ∈ (vertexRestriction i u c k).range ↔
      (∀ v : (facetPolyhedron i u c).extremePoints ℝ,
          restrictVars k (activeSet (facetPairing i u) c v) (f v) = f v) ∧
        ∀ v w : (facetPolyhedron i u c).extremePoints ℝ, restrictVars k
            (activeSet (facetPairing i u) c v ∩ activeSet (facetPairing i u) c w) (f v) =
          restrictVars k
            (activeSet (facetPairing i u) c v ∩ activeSet (facetPairing i u) c w) (f w) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hf, h⟩ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hf
    refine ⟨fun v ↦ by simp, fun v w ↦ ?_⟩
    simp only [vertexRestriction_apply, restrictVars_restrictVars,
      inter_eq_left.2 inter_subset_left, inter_eq_left.2 inter_subset_right]
  · obtain ⟨p, hp⟩ := exists_forall_restrictVars_eq _ f hf h
    exact (AlgHom.mem_range _).2 ⟨p, funext fun v ↦ by rw [vertexRestriction_apply, hp]⟩

/-- **The Stanley–Reisner ring at the vertices.** For a compact facet polyhedron, the vertex
restriction identifies the Stanley–Reisner ring `k[D] ⧸ I_SR` with its image, the ring of
compatible families of polynomials at the vertices (`TauCeti.Toric.mem_range_vertexRestriction_iff`
for finitely many facets). -/
def stanleyReisnerEquivRange (hc : IsCompact (facetPolyhedron i u c)) :
    (MvPolynomial ι k ⧸ stanleyReisnerIdeal i u c k) ≃ₐ[k] (vertexRestriction i u c k).range :=
  (Ideal.quotientEquivAlgOfEq k (ker_vertexRestriction hc).symm).trans
    (Ideal.quotientKerEquivRange (vertexRestriction i u c k))

@[simp]
theorem coe_stanleyReisnerEquivRange_mk (hc : IsCompact (facetPolyhedron i u c))
    (p : MvPolynomial ι k) :
    (stanleyReisnerEquivRange hc (Ideal.Quotient.mk _ p) :
        (facetPolyhedron i u c).extremePoints ℝ → MvPolynomial ι k) =
      vertexRestriction i u c k p := by
  simp [stanleyReisnerEquivRange, Ideal.quotientKerEquivRange]

/-! ### Linear relations at a smooth vertex -/

variable [Fintype ι] {v : StrongDual ℝ V}

/-- At a smooth vertex, every linear form in the generators of the facets through the vertex is
the restriction of the linear relation of a weight: the weight taking the prescribed values on
the basis of normals at the vertex. -/
theorem IsSmoothVertex.exists_restrictVars_linearRelation_eq (hv : IsSmoothVertex i u c v)
    (a : ι → k) :
    ∃ φ : N →+ k, restrictVars k (activeSet (facetPairing i u) c v) (linearRelation u k φ) =
      restrictVars k (activeSet (facetPairing i u) c v) (∑ j, C (a j) * X j) := by
  refine ⟨(hv.basis.constr ℤ fun j ↦ a j).toAddMonoidHom, ?_⟩
  rw [linearRelation_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, algHom_C, algHom_C]
  by_cases hj : j ∈ activeSet (facetPairing i u) c v
  · rw [← hv.basis_apply ⟨j, hj⟩, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]
  · rw [restrictVars_X_of_notMem hj, mul_zero, mul_zero]

/-- At a smooth vertex, a weight whose linear relation restricts to zero is zero: the restriction
of linear relations is injective on weights. -/
theorem IsSmoothVertex.restrictVars_linearRelation_eq_zero_iff (hv : IsSmoothVertex i u c v)
    {φ : N →+ k} :
    restrictVars k (activeSet (facetPairing i u) c v) (linearRelation u k φ) = 0 ↔ φ = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- The coefficient of `D j` for a facet `j` through `v` is `φ (u j)`, so `φ` vanishes on the
  -- basis of normals at `v`.
  refine AddMonoidHom.toIntLinearMap_injective (hv.basis.ext fun j ↦ ?_)
  have hj := congr_arg (·.coeff (Finsupp.single (j : ι) 1)) h
  simp [coeff_restrictVars, j.property] at hj
  simpa [hv.basis_apply] using hj

end TauCeti.Toric
