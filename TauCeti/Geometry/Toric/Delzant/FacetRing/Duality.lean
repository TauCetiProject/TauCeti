/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.TopDegree
public import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Poincaré duality for the facet ring of a Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope, with primitive inward normals
`u : ι → N` in an integral lattice `i : N →+ V` of rank `n`, and let
`FacetRing i u c k = k[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), graded by `D j ↦ 1`, the expected presentation of the cohomology of
the symplectic toric manifold `M_Δ`. Its degree-`n` part is free of rank one with basis the point
class `pt` (`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`),
so `a ↦ a • pt` identifies `k` with it (`TauCeti.Toric.IsDelzant.pointClassEquiv`). For `m + m' = n`
the product of a class of degree `m` and a class of degree `m'` is then a multiple of `pt`, which
defines the **Poincaré pairing**

`⟨a, b⟩ • pt = a b`

(`TauCeti.Toric.IsDelzant.facetRingPairing`). This file proves that it is a perfect pairing over
every commutative ring `k`, for instance `ℤ`
(`TauCeti.Toric.IsDelzant.isPerfPair_facetRingPairing`): the facet ring of a Delzant polytope is a
Poincaré duality algebra. In particular a class of degree `m` whose products with all classes of
degree `n - m` vanish is zero (`TauCeti.Toric.IsDelzant.eq_zero_of_forall_mul_eq_zero`). Since the
facet ring is the expected presentation of `H^*(M_Δ; ℤ)`, this is the algebraic counterpart of
Poincaré duality for the compact oriented `2n`-manifold `M_Δ`; the identification of the facet ring
with that cohomology is not proved here.

**Dual bases from opposite directions.** Choose a direction `x ∈ V` on which no edge vector of `Δ`
vanishes. The classes of the descending monomials `τ_v = ∏_{j ∈ D_x(v)} D j` of the vertices `v`
with `m` descending edges form a basis of the degree-`m` part
(`TauCeti.Toric.IsDelzant.facetRingHomogeneousBasis`). For the opposite direction `-x` the
descending facets of `v` are the remaining facets through `v`
(`TauCeti.Toric.IsDelzant.mem_descendingFacets_neg_iff`), so the descending monomials `τ'_w` for
`-x` of the vertices with `m` descending edges for `x` form a basis of the degree-`n - m` part, and

* `τ_v τ'_v` is the monomial of all the facets through `v`, whose class is `pt`
  (`TauCeti.Toric.IsDelzant.mk_descendingMonomial_mul_descendingMonomial_neg_eq_pointClass`);
* if `w ≠ v` is no higher than `v`, that is `⟨w, x⟩ ≤ ⟨v, x⟩`, then the facets of `τ_v` and `τ'_w`
  form a nonface (`TauCeti.Toric.IsDelzant.isNonface_descendingFacets_union_descendingFacets_neg`),
  so `τ_v τ'_w = 0` in the facet ring
  (`TauCeti.Toric.IsDelzant.mk_descendingMonomial_mul_descendingMonomial_neg_eq_zero`). Indeed a
  point `p` of `Δ` on all the descending facets of `v` for `x` is `v` or higher than `v`, and a
  point on all the descending facets of `w` for `-x` is `w` or lower than `w`, by the comparison of
  a point with a smooth vertex (`TauCeti.Toric.IsSmoothVertex.eq_or_apply_lt_apply`).

Ordering the vertices by their height `⟨v, x⟩`, the Gram matrix of the pairing in these two bases
is block triangular with identity diagonal blocks, so its determinant is `1`, and the pairing is
perfect (`Module.Basis.isPerfPair_of_isUnit_det`).

## Main definitions

* `TauCeti.Toric.IsDelzant.pointClassEquiv`: the identification `a ↦ a • pt` of `k` with the
  degree-`n` part of the facet ring.
* `TauCeti.Toric.IsDelzant.facetRingPairing`: the Poincaré pairing of the degree-`m` and the
  degree-`m'` parts of the facet ring, for `m + m' = n`.

## Main results

* `TauCeti.Toric.IsDelzant.facetRingPairing_eq_iff`: `⟨a, b⟩ = r` exactly when `a b = r • pt`.
* `TauCeti.Toric.IsDelzant.card_descendingFacets_neg_add_card_descendingFacets_eq_finrank`: a
  vertex has `n` edges, each descending for exactly one of `x` and `-x`.
* `TauCeti.Toric.IsDelzant.mk_descendingMonomial_mul_descendingMonomial_neg_eq_pointClass`,
  `TauCeti.Toric.IsDelzant.mk_descendingMonomial_mul_descendingMonomial_neg_eq_zero`: the products
  of the descending monomials for `x` and for `-x`.
* `TauCeti.Toric.IsDelzant.isPerfPair_facetRingPairing`: the Poincaré pairing is perfect.
* `TauCeti.Toric.IsDelzant.eq_zero_of_forall_mul_eq_zero`: a class of degree `m` killed by all
  classes of degree `n - m` vanishes.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
* M. Brion, *Piecewise polynomial functions, convex polytopes and enumerative geometry*, in
  *Parameter Spaces*, Banach Center Publications 36, 1996, 25–44 (bases of the cohomology from a
  generic height function).
-/

public section

noncomputable section

open Set MvPolynomial

namespace TauCeti.Toric

namespace IsDelzant

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {k : Type*} [CommRing k]
  (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)

/-! ### Descending facets for the opposite direction -/

section Opposite

variable {x : V} {v : (facetPolyhedron i u c).extremePoints ℝ}

/-- For a direction `x` on which no edge vector at `v` vanishes, a facet descends at `v` for `-x`
exactly when it passes through `v` and does not descend for `x`. -/
theorem mem_descendingFacets_neg_iff
    (hx : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) {j : ι} :
    j ∈ hΔ.descendingFacets hi (-x) v ↔
      j ∈ activeSet (facetPairing i u) c v ∧ j ∉ hΔ.descendingFacets hi x v := by
  simp only [mem_descendingFacets, map_neg, neg_neg_iff_pos, not_exists, not_lt]
  exact ⟨fun ⟨hj, hpos⟩ ↦ ⟨hj, fun _ ↦ hpos.le⟩,
    fun ⟨hj, hle⟩ ↦ ⟨hj, (hle hj).lt_of_ne (hx ⟨j, hj⟩).symm⟩⟩

/-- The descending facets of `v` for `-x` and for `x` are disjoint. -/
theorem disjoint_descendingFacets_neg :
    Disjoint (hΔ.descendingFacets hi (-x) v) (hΔ.descendingFacets hi x v) := by
  refine Finset.disjoint_left.2 fun _ hj hj' ↦ ?_
  obtain ⟨_, hpos⟩ := mem_descendingFacets.1 hj
  obtain ⟨_, hneg⟩ := mem_descendingFacets.1 hj'
  rw [map_neg, neg_neg_iff_pos] at hpos
  exact lt_asymm hpos hneg

/-- Together, the descending facets of `v` for `-x` and for `x` are the facets through `v`. -/
theorem coe_descendingFacets_neg_union_descendingFacets_eq_activeSet [DecidableEq ι]
    (hx : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) :
    ((hΔ.descendingFacets hi (-x) v ∪ hΔ.descendingFacets hi x v : Finset ι) : Set ι) =
      activeSet (facetPairing i u) c v := by
  ext j
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe,
    hΔ.mem_descendingFacets_neg_iff hi hx]
  refine ⟨fun h ↦ h.elim And.left fun hj ↦ coe_descendingFacets_subset v hj, fun hj ↦ ?_⟩
  by_cases h : j ∈ hΔ.descendingFacets hi x v
  exacts [Or.inr h, Or.inl ⟨hj, h⟩]

/-- **Each edge descends for exactly one of `x` and `-x`.** For a direction `x` on which no edge
vector at `v` vanishes, the numbers of descending edges of `v` for `-x` and for `x` add up to the
rank. -/
theorem card_descendingFacets_neg_add_card_descendingFacets_eq_finrank
    (hx : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) :
    (hΔ.descendingFacets hi (-x) v).card + (hΔ.descendingFacets hi x v).card =
      Module.finrank ℤ N := by
  classical
  rw [← Finset.card_union_of_disjoint (hΔ.disjoint_descendingFacets_neg hi),
    ← (hΔ.isSmoothVertex v v.property).ncard_activeSet,
    ← hΔ.coe_descendingFacets_neg_union_descendingFacets_eq_activeSet hi hx, Set.ncard_coe_finset]

/-- **The product of the descending monomials of a vertex for `x` and for `-x` is the point
class.** It is the monomial of all the facets through the vertex. -/
theorem mk_descendingMonomial_mul_descendingMonomial_neg_eq_pointClass
    (hx : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0) :
    Ideal.Quotient.mk (facetIdeal i u c k)
        (hΔ.descendingMonomial k hi x v * hΔ.descendingMonomial k hi (-x) v) =
      hΔ.pointClass k hi := by
  classical
  rw [← hΔ.mk_activeMonomial_eq_pointClass hi v,
    activeMonomial_eq_prod (hΔ.coe_descendingFacets_neg_union_descendingFacets_eq_activeSet hi hx),
    Finset.prod_union (hΔ.disjoint_descendingFacets_neg hi), descendingMonomial_def,
    descendingMonomial_def, mul_comm]

/-- **Opposite descending facets of distinct vertices form a nonface.** For a direction `x` on
which no edge vector at `v` or `w` vanishes, if `w ≠ v` and `w` is no higher than `v`, then no
point of the polytope lies on all the descending facets of `v` for `x` and of `w` for `-x`. -/
theorem isNonface_descendingFacets_union_descendingFacets_neg [DecidableEq ι]
    {w : (facetPolyhedron i u c).extremePoints ℝ}
    (hxv : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0)
    (hxw : ∀ j, (hΔ.isSmoothVertex w w.property).edgeBasis hi j x ≠ 0) (hne : w ≠ v)
    (hle : (w : StrongDual ℝ V) x ≤ (v : StrongDual ℝ V) x) :
    IsNonface i u c (hΔ.descendingFacets hi x v ∪ hΔ.descendingFacets hi (-x) w) := by
  refine isNonface_def.2 fun p hp hsub ↦ ?_
  -- A point on the descending facets of `v` for `x` is `v` or higher than `v`.
  have hpv := (hΔ.isSmoothVertex v v.property).eq_or_apply_lt_apply hi hxv hp fun j hj ↦
    hsub (Finset.mem_coe.2 (Finset.mem_union_left _ (mem_descendingFacets.2 ⟨j.property, hj⟩)))
  -- A point on the descending facets of `w` for `-x` is `w` or lower than `w`.
  have hpw := (hΔ.isSmoothVertex w w.property).eq_or_apply_lt_apply hi (z := -x)
    (fun j ↦ by rw [map_neg, neg_ne_zero]; exact hxw j) hp fun j hj ↦
    hsub (Finset.mem_coe.2 (Finset.mem_union_right _ (mem_descendingFacets.2 ⟨j.property, hj⟩)))
  rw [map_neg, map_neg, neg_lt_neg_iff] at hpw
  rcases hpv with rfl | hpv
  · rcases hpw with h | h
    · exact hne (Subtype.ext h.symm)
    · exact h.not_ge hle
  · rcases hpw with rfl | h
    · exact hpv.not_ge hle
    · exact (hpv.trans h).not_ge hle

/-- **The product of opposite descending monomials of distinct vertices vanishes.** For a direction
`x` on which no edge vector at `v` or `w` vanishes, if `w ≠ v` and `w` is no higher than `v`, then
the product of the descending monomial of `v` for `x` and that of `w` for `-x` vanishes in the
facet ring. -/
theorem mk_descendingMonomial_mul_descendingMonomial_neg_eq_zero
    {w : (facetPolyhedron i u c).extremePoints ℝ}
    (hxv : ∀ j, (hΔ.isSmoothVertex v v.property).edgeBasis hi j x ≠ 0)
    (hxw : ∀ j, (hΔ.isSmoothVertex w w.property).edgeBasis hi j x ≠ 0) (hne : w ≠ v)
    (hle : (w : StrongDual ℝ V) x ≤ (v : StrongDual ℝ V) x) :
    Ideal.Quotient.mk (facetIdeal i u c k)
        (hΔ.descendingMonomial k hi x v * hΔ.descendingMonomial k hi (-x) w) = 0 := by
  classical
  rw [Ideal.Quotient.eq_zero_iff_mem, descendingMonomial_def, descendingMonomial_def,
    ← Finset.prod_union_inter]
  exact stanleyReisnerIdeal_le_facetIdeal i u c k (Ideal.mul_mem_right _ _
    (hΔ.isNonface_descendingFacets_union_descendingFacets_neg hi hxv hxw hne
      hle).prod_mem_stanleyReisnerIdeal)

end Opposite

/-! ### The Poincaré pairing -/

variable (k) in
/-- **The point class identifies `k` with the top degree of the facet ring.** The linear
equivalence `a ↦ a • pt` from `k` onto the degree-`rank N` part of the facet ring of a Delzant
polytope. -/
def pointClassEquiv : k ≃ₗ[k] facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N) :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton k _ (hΔ.pointClass k hi)).codRestrict _ fun a ↦
      Submodule.smul_mem _ a (hΔ.pointClass_mem_facetRingHomogeneousSubmodule k hi))
    ⟨fun a b hab ↦ sub_eq_zero.1 <| (hΔ.smul_pointClass_eq_zero_iff hi).1 <| by
        rw [sub_smul, sub_eq_zero]
        exact congrArg Subtype.val hab,
      fun q ↦ by
        have hq : (q : FacetRing i u c k) ∈ k ∙ hΔ.pointClass k hi := by
          rw [← hΔ.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass k hi]
          exact q.property
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hq
        exact ⟨a, Subtype.ext ha⟩⟩

/-- The class of top degree corresponding to `a ∈ k` is `a • pt`. -/
@[simp]
theorem coe_pointClassEquiv_apply (a : k) :
    (hΔ.pointClassEquiv k hi a : FacetRing i u c k) = a • hΔ.pointClass k hi :=
  (rfl)

/-- A class of top degree is the multiple of the point class by its coordinate. -/
@[simp]
theorem pointClassEquiv_symm_apply_smul_pointClass
    (q : facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N)) :
    (hΔ.pointClassEquiv k hi).symm q • hΔ.pointClass k hi = q := by
  rw [← coe_pointClassEquiv_apply, LinearEquiv.apply_symm_apply]

variable (k) in
/-- **The Poincaré pairing of the facet ring.** For `m + m' = rank N`, the product of a class `a`
of degree `m` and a class `b` of degree `m'` of the facet ring of a Delzant polytope has degree
`rank N`, so it is a multiple `⟨a, b⟩ • pt` of the point class; this is the pairing
`(a, b) ↦ ⟨a, b⟩` (`TauCeti.Toric.IsDelzant.facetRingPairing_eq_iff`). -/
def facetRingPairing {m m' : ℕ} (h : m + m' = Module.finrank ℤ N) :
    facetRingHomogeneousSubmodule i u c k m →ₗ[k]
      facetRingHomogeneousSubmodule i u c k m' →ₗ[k] k :=
  LinearMap.mk₂ k (fun a b ↦ (hΔ.pointClassEquiv k hi).symm
      ⟨(a : FacetRing i u c k) * b, by
        rw [← h]
        exact SetLike.mul_mem_graded a.property b.property⟩)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [add_mul])
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [smul_mul_assoc])
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp [mul_add])
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp [mul_smul_comm])

/-- **The Poincaré pairing, characterized.** `⟨a, b⟩ = r` exactly when `a b = r • pt`. -/
theorem facetRingPairing_eq_iff {m m' : ℕ} (h : m + m' = Module.finrank ℤ N)
    (a : facetRingHomogeneousSubmodule i u c k m) (b : facetRingHomogeneousSubmodule i u c k m')
    (r : k) :
    hΔ.facetRingPairing k hi h a b = r ↔
      (a : FacetRing i u c k) * b = r • hΔ.pointClass k hi := by
  rw [facetRingPairing, LinearMap.mk₂_apply, LinearEquiv.symm_apply_eq, Subtype.ext_iff,
    coe_pointClassEquiv_apply, eq_comm]

/-- The product of a class of degree `m` and a class of degree `m'` is their Poincaré pairing
times the point class. -/
@[simp]
theorem facetRingPairing_smul_pointClass {m m' : ℕ} (h : m + m' = Module.finrank ℤ N)
    (a : facetRingHomogeneousSubmodule i u c k m) (b : facetRingHomogeneousSubmodule i u c k m') :
    hΔ.facetRingPairing k hi h a b • hΔ.pointClass k hi = (a : FacetRing i u c k) * b :=
  ((hΔ.facetRingPairing_eq_iff hi h a b _).1 rfl).symm

/-! ### Perfectness of the pairing -/

variable (k) in
/-- **Poincaré duality for the facet ring.** For a Delzant polytope and `m + m' = rank N`, the
Poincaré pairing of the degree-`m` and the degree-`m'` parts of the facet ring is perfect, over
every commutative ring `k`. -/
instance isPerfPair_facetRingPairing {m m' : ℕ} (h : m + m' = Module.finrank ℤ N) :
    (hΔ.facetRingPairing k hi h).IsPerfPair := by
  classical
  have := hi.finiteDimensional
  have : Fintype ((facetPolyhedron i u c).extremePoints ℝ) :=
    (finite_extremePoints_facetPolyhedron (i := i) (u := u) (c := c)).fintype
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  have hx' : ∀ v (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ) j,
      (hΔ.isSmoothVertex v hv).edgeBasis hi j (-x) ≠ 0 := fun v hv j ↦ by
    rw [map_neg, neg_ne_zero]
    exact hx v hv j
  -- The vertices with `m` descending edges for `x` are those with `m'` descending edges for `-x`.
  let e : {v : (facetPolyhedron i u c).extremePoints ℝ // (hΔ.descendingFacets hi x v).card = m} ≃
      {v : (facetPolyhedron i u c).extremePoints ℝ //
        (hΔ.descendingFacets hi (-x) v).card = m'} :=
    Equiv.subtypeEquivRight fun v ↦ by
      have := hΔ.card_descendingFacets_neg_add_card_descendingFacets_eq_finrank hi (hx v v.property)
      omega
  let b := hΔ.facetRingHomogeneousBasis k hi hx m
  let b' := (hΔ.facetRingHomogeneousBasis k hi hx' m').reindex e.symm
  refine Module.Basis.isPerfPair_of_isUnit_det b b' _ ?_
  set G := LinearMap.toMatrix₂ b b' (hΔ.facetRingPairing k hi h) with hGdef
  -- The entries of the Gram matrix are the products of opposite descending monomials.
  have hG (v w) : (G v w) • hΔ.pointClass k hi = Ideal.Quotient.mk (facetIdeal i u c k)
      (hΔ.descendingMonomial k hi x v.val * hΔ.descendingMonomial k hi (-x) w.val) := by
    rw [hGdef, LinearMap.toMatrix₂_apply, facetRingPairing_smul_pointClass, map_mul]
    simp only [b, b', e, coe_facetRingHomogeneousBasis_apply, Module.Basis.coe_reindex,
      Equiv.symm_symm, Function.comp_apply, Equiv.subtypeEquivRight_apply_coe]
  have hdiag (v) : G v v = 1 := by
    rw [← sub_eq_zero, ← hΔ.smul_pointClass_eq_zero_iff (k := k) hi, sub_smul, hG, one_smul,
      hΔ.mk_descendingMonomial_mul_descendingMonomial_neg_eq_pointClass hi (hx _ v.val.property),
      sub_self]
  have hzero {v w : {v : (facetPolyhedron i u c).extremePoints ℝ //
      (hΔ.descendingFacets hi x v).card = m}} (hne : w ≠ v)
      (hle : (w.val : StrongDual ℝ V) x ≤ (v.val : StrongDual ℝ V) x) : G v w = 0 := by
    rw [← hΔ.smul_pointClass_eq_zero_iff (k := k) hi, hG,
      hΔ.mk_descendingMonomial_mul_descendingMonomial_neg_eq_zero hi (hx _ v.val.property)
        (hx _ w.val.property) (fun h ↦ hne (Subtype.ext h)) hle]
  -- Ordered by height, the Gram matrix is block triangular with identity diagonal blocks.
  have hblock : G.BlockTriangular fun v ↦ (v.val : StrongDual ℝ V) x :=
    fun v w hlt ↦ hzero (fun hwv ↦ hlt.ne (by rw [hwv])) hlt.le
  rw [hblock.det, Finset.prod_eq_one fun a _ ↦ ?_]
  · exact isUnit_one
  have hone : G.toSquareBlock (fun v ↦ (v.val : StrongDual ℝ V) x) a = 1 := by
    ext ⟨v, hv⟩ ⟨w, hw⟩
    rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply]
    by_cases hvw : v = w
    · subst hvw
      rw [Matrix.one_apply_eq, hdiag]
    · rw [Matrix.one_apply_ne fun h ↦ hvw (congrArg Subtype.val h)]
      exact hzero (Ne.symm hvw) (hw.trans hv.symm).le
  rw [hone, Matrix.det_one]

include hΔ hi in
/-- **A class killed by all complementary classes vanishes.** In the facet ring of a Delzant
polytope, a class of degree `m` whose products with all classes of degree `rank N - m` vanish is
zero. -/
theorem eq_zero_of_forall_mul_eq_zero {m : ℕ} {a : FacetRing i u c k}
    (ha : a ∈ facetRingHomogeneousSubmodule i u c k m)
    (h : ∀ b ∈ facetRingHomogeneousSubmodule i u c k (Module.finrank ℤ N - m), a * b = 0) :
    a = 0 := by
  -- Above the top degree, `rank N - m = 0` and `a = a * 1` is already a complementary product.
  by_cases hm : m ≤ Module.finrank ℤ N
  swap
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hm)] at h
    simpa using h 1 SetLike.GradedOne.one_mem
  have hmm : m + (Module.finrank ℤ N - m) = Module.finrank ℤ N := Nat.add_sub_cancel' hm
  have hsep := (inferInstance : (hΔ.facetRingPairing k hi hmm).IsPerfPair).separatingLeft
  refine congrArg Subtype.val (hsep ⟨a, ha⟩ fun b ↦ ?_)
  rw [hΔ.facetRingPairing_eq_iff hi hmm, zero_smul]
  exact h b b.property

end IsDelzant

end TauCeti.Toric
