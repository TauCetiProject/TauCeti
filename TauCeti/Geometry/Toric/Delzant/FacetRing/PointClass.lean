/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Edge
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Basic

/-!
# The point class of the facet ring of a Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope, with primitive inward normals
`u : ι → N` in an integral lattice `i : N →+ V`, and let
`FacetRing i u c k = k[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the ring which presents the cohomology of the symplectic toric
manifold `M_Δ`. At a vertex `v` exactly `rank N` facets meet, and the product of their generators

`∏_{j ∈ A(v)} D j`

(`TauCeti.Toric.activeMonomial`, for the set `A(v)` of facets through `v`) is the monomial of the
fixed point of `M_Δ` over `v`, the transverse intersection of the `rank N` facet divisors through
it. This file proves that all these monomials have the same class in the facet ring
(`TauCeti.Toric.IsDelzant.mk_activeMonomial_eq`): the **point class** of `Δ`
(`TauCeti.Toric.IsDelzant.pointClass`), whatever the vertex. The comparison of the facet ring with
the cohomology of `M_Δ` is not made here.

Since the edge graph of `Δ` is connected (`TauCeti.Toric.IsDelzant.connected_edgeGraph`), it is
enough to compare the two ends `v` and `w` of an edge. Along the edge leaving `v` off the facet `j`,
`j` is exchanged for a facet `j'`, and the other facets `s = A(v) \ {j}` through `v` pass through
`w`. Let `φ` be the coordinate on `u j` in the basis of normals at `v`, a weight `N →+ ℤ`.
Multiplying its linear relation `∑ l, φ (u l) D l` by `∏_{l ∈ s} D l`
(`TauCeti.Toric.sum_smul_mkₐ_X_mul_eq_zero`) leaves, modulo the Stanley–Reisner ideal, only the
terms `l = j` and `l = j'`:

* for `l ∈ s`, `φ (u l) = 0`;
* for `l ∉ A(v) ∪ {j'}`, no point of the segment `[v, w]`, the face cut out by `s`
  (`TauCeti.Toric.IsDelzant.facetFace_sdiff_singleton_eq_segment`), lies on `l`, so `s ∪ {l}` is a
  nonface (`TauCeti.Toric.IsDelzant.isNonface_insert_of_notMem_activeSet`);
* `φ (u j) = 1` and, by the wall relation, `φ (u j') = -1`
  (`TauCeti.Toric.IsDelzant.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd`).

So `∏_{A(v)} D - ∏_{A(w)} D = D j ∏_s D - D j' ∏_s D` lies in `I_SR + J`
(`TauCeti.Toric.IsDelzant.mk_activeMonomial_edgeEnd`).

## Main definitions

* `TauCeti.Toric.activeMonomial i u c k x`: the monomial `∏ j D j` of the facets through `x`.
* `TauCeti.Toric.IsDelzant.pointClass hΔ k hi`: the point class of a Delzant polytope, the common
  class in the facet ring of the monomials of its vertices.

## Main results

* `TauCeti.Toric.IsDelzant.isNonface_insert_of_notMem_activeSet`: a facet missing both ends of an
  edge forms a nonface with the facets containing the edge.
* `TauCeti.Toric.IsDelzant.mk_activeMonomial_edgeEnd`: the two ends of an edge have the same
  monomial class.
* `TauCeti.Toric.IsDelzant.mk_activeMonomial_eq`: all vertices have the same monomial class.
* `TauCeti.Toric.IsDelzant.mk_activeMonomial_eq_pointClass`: the monomial class of every vertex
  is the point class.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring and the class of a point).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Set MvPolynomial

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (i : N →+ V) (u : ι → N) (c : ι → ℝ) (k : Type*) [CommRing k]

omit [Fintype ι] in
/-- The monomial `∏ j D j` over the facets `j` through the point `x`. At a vertex of a Delzant
polytope, its class in the facet ring is the point class
(`TauCeti.Toric.IsDelzant.mk_activeMonomial_eq`). -/
def activeMonomial [Finite ι] (x : StrongDual ℝ V) : MvPolynomial ι k :=
  ∏ j ∈ (toFinite (activeSet (facetPairing i u) c x)).toFinset, X j

variable {i u c k}

omit [Fintype ι] in
theorem activeMonomial_def [Finite ι] (x : StrongDual ℝ V) :
    activeMonomial i u c k x = ∏ j ∈ (toFinite (activeSet (facetPairing i u) c x)).toFinset, X j :=
  (rfl)

omit [Fintype ι] in
/-- Splitting off one factor of the monomial of the facets through `x`. -/
theorem activeMonomial_eq_X_mul_prod [Finite ι] {x : StrongDual ℝ V} {j : ι}
    (hj : j ∈ activeSet (facetPairing i u) c x) :
    activeMonomial i u c k x =
      X j * ∏ l ∈ (toFinite (activeSet (facetPairing i u) c x \ {j})).toFinset, X l := by
  classical
  rw [activeMonomial_def, ← Finset.prod_insert (s := (toFinite _).toFinset)
    (by simp)]
  congr 1
  ext l
  simp only [Finite.mem_toFinset, Finset.mem_insert, mem_sdiff, mem_singleton_iff]
  by_cases hl : l = j
  · simp [hl, hj]
  · simp [hl]

omit [Fintype ι] in
/-- The monomial of the facets through `x` is the product over any finite set of facets whose
coercion is the set of facets through `x`. -/
theorem activeMonomial_eq_prod [Finite ι] {x : StrongDual ℝ V} {F : Finset ι}
    (hF : (F : Set ι) = activeSet (facetPairing i u) c x) :
    activeMonomial i u c k x = ∏ j ∈ F, X j := by
  rw [activeMonomial_def]
  congr 1
  exact Finset.coe_injective (by rw [Finite.coe_toFinset, hF])

namespace IsDelzant

omit [Fintype ι] in
/-- **Nonfaces along an edge.** A facet `l` through neither end of the edge leaving the vertex `v`
off the facet `j` forms a nonface with the facets through `v` other than `j`. -/
theorem isNonface_insert_of_notMem_activeSet [Finite ι] [DecidableEq ι]
    (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
    {v : (facetPolyhedron i u c).extremePoints ℝ}
    {j : activeSet (facetPairing i u) c v} {l : ι} (hlv : l ∉ activeSet (facetPairing i u) c v)
    (hlw : l ∉ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j)) {S : Finset ι}
    (hS : (S : Set ι) = activeSet (facetPairing i u) c v \ {(j : ι)}) :
    IsNonface i u c (insert l S) := by
  refine isNonface_def.2 fun x hx hsub ↦ ?_
  have hxF : x ∈ facetFace i u c (activeSet (facetPairing i u) c v \ {(j : ι)}) :=
    mem_facetFace.2 ⟨hx, fun l' hl' ↦ mem_activeSet_facetPairing.1
      (hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 (hS ▸ hl')))))⟩
  exact (hΔ.activeSet_subset_union_of_mem_facetFace hi hxF
    (hsub (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))).elim hlv hlw

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- **The two ends of an edge have the same monomial class.** The monomials of the facets through
the two ends of an edge of a Delzant polytope have the same class in the facet ring. -/
theorem mk_activeMonomial_edgeEnd (v : (facetPolyhedron i u c).extremePoints ℝ)
    (j : activeSet (facetPairing i u) c v) :
    Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k (hΔ.edgeEnd hi v j)) =
      Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k v) := by
  classical
  set hv := hΔ.isSmoothVertex v v.property
  set s := activeSet (facetPairing i u) c v \ {(j : ι)}
  set m : MvPolynomial ι k := ∏ l ∈ (toFinite s).toFinset, X l
  obtain ⟨j', hj'v, hw⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := v) (j := j)
  have hj'w : j' ∈ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) := hw ▸ mem_insert j' s
  -- The monomials of the two ends are `D j' m` and `D j m`, for `m = ∏_s D`.
  have hws : activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) \ {j'} = s := by
    rw [hw]
    ext l
    refine ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, ?_⟩⟩
    rintro rfl
    exact hj'v h.1
  rw [activeMonomial_eq_X_mul_prod hj'w, activeMonomial_eq_X_mul_prod j.property]
  simp only [hws]
  -- The linear relation of `φ`, the coordinate on `u j` in the basis of normals at `v`.
  set φ : N →+ k := (Int.castAddHom k).comp (hv.basis.coord j).toAddMonoidHom
  have hφ (l : ι) : φ (u l) = (hv.basis.repr (u l) j : k) := by
    simp [φ, Module.Basis.coord_apply]
  have hrel := sum_smul_mkₐ_X_mul_eq_zero i u c φ m
  -- Every term but those of `j` and `j'` vanishes: `φ (u l) = 0` for the other facets `l`
  -- through `v`, and the other facets form nonfaces with `s`.
  have hterm (l : ι) (hlj : l ≠ j) (hlj' : l ≠ j') :
      φ (u l) • Ideal.Quotient.mkₐ k (facetIdeal i u c k) (X l * m) = 0 := by
    by_cases hlv : l ∈ activeSet (facetPairing i u) c v
    · rw [hφ, ← hv.basis_apply ⟨l, hlv⟩, Module.Basis.repr_self_apply,
        ite_eq_right fun h ↦ hlj (congr_arg Subtype.val h), Int.cast_zero, zero_smul]
    · have hlw : l ∉ activeSet (facetPairing i u) c (hΔ.edgeEnd hi v j) := by
        rw [hw]
        exact fun h ↦ h.elim hlj' fun h ↦ hlv h.1
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2, smul_zero]
      refine stanleyReisnerIdeal_le_facetIdeal i u c k ?_
      rw [← Finset.prod_insert ((toFinite s).mem_toFinset.not.2 fun h ↦ hlv h.1)]
      exact (hΔ.isNonface_insert_of_notMem_activeSet hi hlv hlw
        (Finite.coe_toFinset _)).prod_mem_stanleyReisnerIdeal
  -- So `π (D j m) - π (D j' m) = 0`, by the values `φ (u j) = 1` and `φ (u j') = -1`.
  rw [Finset.sum_eq_add_of_mem (j : ι) j' (Finset.mem_univ _) (Finset.mem_univ _)
    (fun h ↦ hj'v (h ▸ j.property)) fun l _ hl ↦ hterm l hl.1 hl.2] at hrel
  simp only [hφ, hv.basis_repr_self j, Finsupp.single_eq_same,
    hΔ.basis_repr_eq_neg_one_of_mem_activeSet_edgeEnd hi hj'w hj'v, Int.cast_one, Int.cast_neg,
    one_smul, neg_one_smul, add_neg_eq_zero, Ideal.Quotient.mkₐ_eq_mk] at hrel
  exact hrel.symm

/-- **The point class of a Delzant polytope.** The monomials `∏_{j ∈ A(v)} D j` of the facets
through the vertices `v` of a Delzant polytope all have the same class in the facet ring. -/
theorem mk_activeMonomial_eq (v w : (facetPolyhedron i u c).extremePoints ℝ) :
    Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k v) =
      Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k w) := by
  obtain ⟨p⟩ := (hΔ.connected_edgeGraph hi).preconnected v w
  induction p with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨j, rfl⟩ := (hΔ.edgeGraph_adj_iff hi).1 h
    exact (hΔ.mk_activeMonomial_edgeEnd hi _ j).symm.trans ih

variable (k) in
/-- **The point class** of a Delzant polytope: the class in the facet ring of the monomial
`∏_{j ∈ A(v)} D j` of the facets through a vertex `v`. It does not depend on the vertex
(`TauCeti.Toric.IsDelzant.mk_activeMonomial_eq_pointClass`). -/
def pointClass : FacetRing i u c k :=
  have := hi.finiteDimensional
  Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k hΔ.extremePoints_nonempty.some)

/-- The monomial of the facets through any vertex of a Delzant polytope has the point class as its
class in the facet ring. -/
theorem mk_activeMonomial_eq_pointClass (v : (facetPolyhedron i u c).extremePoints ℝ) :
    Ideal.Quotient.mk (facetIdeal i u c k) (activeMonomial i u c k v) = hΔ.pointClass k hi := by
  have := hi.finiteDimensional
  exact hΔ.mk_activeMonomial_eq hi v ⟨_, hΔ.extremePoints_nonempty.some_mem⟩

end IsDelzant

end TauCeti.Toric
