/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.Graded
public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass

/-!
# The top degree of the facet ring of a Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope, with primitive inward normals
`u : ι → N` in an integral lattice `i : N →+ V` of rank `n`, and let
`FacetRing i u c k = k[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the expected presentation of the cohomology of the symplectic toric
manifold `M_Δ`, with `D j` in degree `1` (cohomological degree `2`). This file shows that the
facet ring stops in degree `n`, and that its degree-`n` part is free of rank one over `k`, with
basis the point class `pt` (`TauCeti.Toric.IsDelzant.pointClass`), the common class of the
monomials `∏_{j ∈ A(v)} D j` of the facets through the vertices `v`:

* the degree-`m` part vanishes for `m > n`
  (`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_eq_bot`);
* the degree-`n` part is `k ∙ pt`
  (`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`), and
  `a • pt = 0` only for `a = 0` (`TauCeti.Toric.IsDelzant.smul_pointClass_eq_zero_iff`), so over
  a nontrivial ring `pt ≠ 0` and the degree-`n` part has rank one
  (`TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_finrank`).

This is the algebraic form of the fact that the compact connected `2n`-manifold `M_Δ` has
cohomology up to degree `2n`, with `H^(2n)(M_Δ)` spanned by the class of a point.

**Descending edges.** Choose a direction `x ∈ V` on which no edge vector of `Δ` vanishes. The
degree-`m` part of the facet ring has a basis given by the descending monomials of the vertices
with exactly `m` descending edges
(`TauCeti.Toric.IsDelzant.facetRingHomogeneousBasis`). The descending facets of a vertex are among
the `n` facets through it, so no vertex has more than `n` descending edges
(`TauCeti.Toric.IsDelzant.card_descendingFacets_le`), and a vertex has exactly `n` of them when
all the facets through it descend
(`TauCeti.Toric.IsDelzant.card_descendingFacets_eq_finrank_iff`). The descending monomial of such
a vertex is the monomial of all the facets through it, whose class is the point class.

**The top vertex.** A vertex at which all edges descend is the unique maximum of `⟨·, x⟩` on `Δ`
(`TauCeti.Toric.IsDelzant.apply_lt_apply_of_card_descendingFacets_eq_finrank`), by the comparison
of a point with a smooth vertex (`TauCeti.Toric.IsSmoothVertex.eq_or_apply_lt_apply`) applied to
`-x`. Conversely, along each edge leaving a vertex `v` at which `⟨·, x⟩` is maximal among the
vertices, the value of `⟨·, x⟩` decreases, so all edges descend at `v`
(`TauCeti.Toric.IsDelzant.card_descendingFacets_eq_finrank_iff_forall_apply_le`). Hence exactly
one vertex has `n` descending edges
(`TauCeti.Toric.IsDelzant.existsUnique_card_descendingFacets_eq_finrank`), and its descending
monomial spans the degree-`n` part freely.

## Main results

* `TauCeti.Toric.IsDelzant.card_descendingFacets_eq_finrank_iff_forall_apply_le`: all edges at a
  vertex descend exactly when the direction is maximal there among the vertices.
* `TauCeti.Toric.IsDelzant.existsUnique_card_descendingFacets_eq_finrank`: for a generic direction,
  exactly one vertex has `rank N` descending edges, the maximum of the direction on `Δ`.
* `TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_eq_bot`: the facet ring vanishes in
  degrees above `rank N`.
* `TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`: the
  degree-`rank N` part of the facet ring is spanned by the point class.
* `TauCeti.Toric.IsDelzant.smul_pointClass_eq_zero_iff`,
  `TauCeti.Toric.IsDelzant.pointClass_ne_zero`: the point class is linearly independent, and
  nonzero over a nontrivial ring.
* `TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_finrank`: the degree-`rank N`
  part of the facet ring has rank one.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open Set MvPolynomial

namespace TauCeti.Toric

namespace IsDelzant

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {k : Type*} [CommRing k]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) {x : V}

/-! ### Vertices at which every edge descends -/

/-- At most `rank N` edges descend at a vertex: the descending facets are among the `rank N` facets
through it. -/
theorem card_descendingFacets_le (v : (facetPolyhedron i u c).extremePoints ℝ) :
    (hΔ.descendingFacets hi x v).card ≤ Module.finrank ℤ N := by
  rw [← (hΔ.isSmoothVertex v v.property).ncard_activeSet, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (coe_descendingFacets_subset v) (toFinite _)

/-- A vertex has `rank N` descending edges exactly when all the facets through it descend. -/
theorem card_descendingFacets_eq_finrank_iff (v : (facetPolyhedron i u c).extremePoints ℝ) :
    (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N ↔
      (hΔ.descendingFacets hi x v : Set ι) = activeSet (facetPairing i u) c v := by
  rw [← (hΔ.isSmoothVertex v v.property).ncard_activeSet, ← Set.ncard_coe_finset]
  refine ⟨fun h ↦ Set.eq_of_subset_of_ncard_le (coe_descendingFacets_subset v) h.ge (toFinite _),
    fun h ↦ by rw [h]⟩

/-- At a vertex with `rank N` descending edges, every edge descends. -/
theorem edgeBasis_apply_neg_of_card_descendingFacets_eq_finrank
    {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hv : (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N)
    (j : activeSet (facetPairing i u) c v) :
    (hΔ.isSmoothVertex v v.property).edgeBasis hi j x < 0 := by
  have hj : (j : ι) ∈ (hΔ.descendingFacets hi x v : Set ι) :=
    ((hΔ.card_descendingFacets_eq_finrank_iff hi v).1 hv).symm ▸ j.property
  obtain ⟨_, hneg⟩ := mem_descendingFacets.1 (Finset.mem_coe.1 hj)
  exact hneg

/-- **A vertex at which every edge descends is the unique maximum.** If all `rank N` edges at a
vertex `v` descend for the direction `x`, then `⟨y, x⟩ < ⟨v, x⟩` for every other point `y` of the
polytope. -/
theorem apply_lt_apply_of_card_descendingFacets_eq_finrank
    {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hv : (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N)
    {y : StrongDual ℝ V} (hy : y ∈ facetPolyhedron i u c) (hyv : y ≠ v) :
    y x < (v : StrongDual ℝ V) x := by
  -- For the direction `-x` every edge at `v` ascends, so `v` is the unique minimum of `⟨·, -x⟩`.
  have hasc (j) : 0 < (hΔ.isSmoothVertex v v.property).edgeBasis hi j (-x) := by
    rw [map_neg, neg_pos]
    exact hΔ.edgeBasis_apply_neg_of_card_descendingFacets_eq_finrank hi hv j
  rcases (hΔ.isSmoothVertex v v.property).eq_or_apply_lt_apply hi (fun j ↦ (hasc j).ne') hy
    (fun j hj ↦ absurd hj (hasc j).not_gt) with h | h
  · exact absurd h hyv
  · rwa [map_neg, map_neg, neg_lt_neg_iff] at h

omit [Fintype ι] in
/-- At a vertex `v` at which `⟨·, x⟩` is maximal among the vertices, every edge on which `x` does
not vanish descends. -/
theorem edgeBasis_apply_neg_of_forall_apply_le [Finite ι]
    {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hmax : ∀ w : (facetPolyhedron i u c).extremePoints ℝ,
      (w : StrongDual ℝ V) x ≤ (v : StrongDual ℝ V) x)
    {j : activeSet (facetPairing i u) c v}
    (hx : (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) :
    (hΔ.isSmoothVertex v v.property).edgeBasis hi j x < 0 := by
  refine hx.lt_or_gt.resolve_right fun hpos ↦ ?_
  -- An ascending edge would end at a vertex higher than `v`.
  have hlt := (hΔ.apply_edgeEnd_lt_iff hi (v := v) (j := j) (z := -x)).2 (by
    rw [map_neg, neg_neg_iff_pos]
    exact hpos)
  rw [map_neg, map_neg, neg_lt_neg_iff] at hlt
  exact (hmax (hΔ.edgeEnd hi v j)).not_gt hlt

/-- **The top vertex, characterized.** For a vertex `v` at which no edge vector vanishes on `x`,
all `rank N` edges at `v` descend exactly when `⟨·, x⟩` is maximal at `v` among the vertices. -/
theorem card_descendingFacets_eq_finrank_iff_forall_apply_le
    {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hx : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) :
    (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N ↔
      ∀ w : (facetPolyhedron i u c).extremePoints ℝ,
        (w : StrongDual ℝ V) x ≤ (v : StrongDual ℝ V) x := by
  refine ⟨fun hv w ↦ ?_, fun hmax ↦ ?_⟩
  · rcases eq_or_ne w v with rfl | hwv
    · exact le_rfl
    · exact (hΔ.apply_lt_apply_of_card_descendingFacets_eq_finrank hi hv
        (extremePoints_subset w.property) fun h ↦ hwv (Subtype.ext h)).le
  · exact (hΔ.card_descendingFacets_eq_finrank_iff hi v).2 (Set.Subset.antisymm
      (coe_descendingFacets_subset v) fun j hj ↦ Finset.mem_coe.2 (mem_descendingFacets.2
        ⟨hj, hΔ.edgeBasis_apply_neg_of_forall_apply_le hi hmax (hx ⟨j, hj⟩)⟩))

/-- **The top vertex.** For a direction `x` on which no edge vector vanishes, exactly one vertex of
a Delzant polytope has `rank N` descending edges: the maximum of `⟨·, x⟩` on the polytope. -/
theorem existsUnique_card_descendingFacets_eq_finrank
    (hx : ∀ v (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) j,
      (hΔ.isSmoothVertex v hv).edgeBasis hi j x ≠ 0) :
    ∃! v : (facetPolyhedron i u c).extremePoints ℝ,
      (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N := by
  have := hi.finiteDimensional
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image _ (fun w : StrongDual ℝ V ↦ w x)
    finite_extremePoints_facetPolyhedron hΔ.extremePoints_nonempty
  refine ⟨⟨v, hv⟩, (hΔ.card_descendingFacets_eq_finrank_iff_forall_apply_le hi (hx v hv)).2
    fun w ↦ hmax w w.property, fun w hw ↦ ?_⟩
  -- A second such vertex would be strictly below the maximum and strictly above it.
  by_contra hne
  exact (hmax w w.property).not_gt (hΔ.apply_lt_apply_of_card_descendingFacets_eq_finrank hi hw
    (extremePoints_subset hv) fun h ↦ hne (Subtype.ext h.symm))

/-- The descending monomial of a vertex with `rank N` descending edges has the point class as its
class in the facet ring. -/
theorem mk_descendingMonomial_eq_pointClass {v : (facetPolyhedron i u c).extremePoints ℝ}
    (hv : (hΔ.descendingFacets hi x v).card = Module.finrank ℤ N) :
    Ideal.Quotient.mk (facetIdeal i u c k) (hΔ.descendingMonomial k hi x v) =
      hΔ.pointClass k hi := by
  rw [← hΔ.mk_activeMonomial_eq_pointClass hi v, descendingMonomial_def, activeMonomial_def]
  congr 2
  ext j
  rw [Finite.mem_toFinset, ← Finset.mem_coe, (hΔ.card_descendingFacets_eq_finrank_iff hi v).1 hv]

/-! ### The graded pieces in degrees at least `rank N` -/

variable (k)

include hΔ hi in
/-- **The facet ring stops in degree `rank N`.** The degree-`m` part of the facet ring of a Delzant
polytope vanishes for `m > rank N`. -/
theorem facetRingHomogeneousSubmodule_eq_bot {m : ℕ} (hm : Module.finrank ℤ N < m) :
    facetRingHomogeneousSubmodule i u c k m = ⊥ := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [← hΔ.span_range_mk_facetIdeal_descendingMonomial_eq_facetRingHomogeneousSubmodule hi hx m]
  have : IsEmpty {v : (facetPolyhedron i u c).extremePoints ℝ //
      (hΔ.descendingFacets hi x v).card = m} :=
    ⟨fun v ↦ (hΔ.card_descendingFacets_le hi v.val).not_gt (v.property ▸ hm)⟩
  rw [range_eq_empty, Submodule.span_empty]

/-- The point class lies in the degree-`rank N` part of the facet ring. -/
theorem pointClass_mem_facetRingHomogeneousSubmodule :
    hΔ.pointClass k hi ∈ facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  rw [← hΔ.mk_descendingMonomial_eq_pointClass hi hv, ← hv]
  exact mk_mem_facetRingHomogeneousSubmodule (hΔ.isHomogeneous_descendingMonomial hi v)

/-- **The top degree of the facet ring is spanned by the point class.** The degree-`rank N` part of
the facet ring of a Delzant polytope is `k ∙ pt`. -/
theorem facetRingHomogeneousSubmodule_finrank_eq_span_pointClass :
    facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N) = k ∙ hΔ.pointClass k hi := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  rw [← hΔ.span_range_mk_facetIdeal_descendingMonomial_eq_facetRingHomogeneousSubmodule hi hx]
  congr 1
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨v, hv⟩, hΔ.mk_descendingMonomial_eq_pointClass
    hi hv⟩)
  rintro _ ⟨w, rfl⟩
  exact hΔ.mk_descendingMonomial_eq_pointClass hi w.property

variable {k}

/-- **The point class is linearly independent.** A multiple `a • pt` of the point class vanishes
only for `a = 0`: the point class is the basis vector of the degree-`rank N` part of the facet ring
given by the top vertex. -/
theorem smul_pointClass_eq_zero_iff {a : k} : a • hΔ.pointClass k hi = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  obtain ⟨v, hv, -⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  let b := hΔ.facetRingHomogeneousBasis k hi hx (Module.finrank ℤ N)
  have hb : (b ⟨v, hv⟩ : FacetRing i u c k) = hΔ.pointClass k hi := by
    rw [coe_facetRingHomogeneousBasis_apply, hΔ.mk_descendingMonomial_eq_pointClass hi hv]
  have h' : a • b ⟨v, hv⟩ = 0 := Subtype.ext (by rw [Submodule.coe_smul, hb, h, Submodule.coe_zero])
  simpa using congrArg (fun z ↦ b.repr z ⟨v, hv⟩) h'

/-- Over a nontrivial ring the point class of a Delzant polytope is nonzero. -/
theorem pointClass_ne_zero [Nontrivial k] : hΔ.pointClass k hi ≠ 0 := fun h ↦
  one_ne_zero ((hΔ.smul_pointClass_eq_zero_iff (k := k) hi).1 (by rw [one_smul, h]))

variable (k) in
include hΔ hi in
/-- Over a nontrivial ring, the degree-`rank N` part of the facet ring of a Delzant polytope has
rank one. -/
theorem finrank_facetRingHomogeneousSubmodule_finrank [Nontrivial k] :
    Module.finrank k (facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N)) = 1 := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard hi hx, ncard_eq_one]
  obtain ⟨v, hv, huniq⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  exact ⟨v, Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩⟩

end IsDelzant

end TauCeti.Toric
