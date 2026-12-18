/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Face.Quotient
public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass
public import TauCeti.Geometry.Toric.Delzant.Pyramid

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The volume identity in the facet ring of every Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope in an integral lattice
`i : N →+ V` of rank `n`, and let `FacetRing i u c ℝ = ℝ[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet
presentation ring (`TauCeti.Toric.FacetRing`), the presentation of the cohomology ring of the
symplectic toric manifold `M_Δ`. Write `h = -∑ j, c j D j`, the class corresponding to `[ω] / 2π`,
and `pt` for the point class (`TauCeti.Toric.IsDelzant.pointClass`). This file proves the volume
identity

`hⁿ = n! vol(Δ) pt`

for every Delzant polytope (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`), with `vol` the
lattice-normalized measure (`TauCeti.Toric.IsIntegralLattice.dualMeasure`). Read on `M_Δ`, it says
that the symplectic volume `∫ ωⁿ / n! = [ω]ⁿ / n!` is `(2π)ⁿ vol(Δ)`. Explicit computations for
simplices, products and small corner chops are in
`TauCeti.Geometry.Toric.Delzant.FacetRing.Volume`, and for the edges of polygons in
`TauCeti.Geometry.Toric.Delzant.FacetRing.Polygon`.

The proof is by induction on the rank, through the facets.

* **Multiplication by a divisor factors through a facet.** The facet `F j` is a Delzant polytope
  of the quotient lattice `N ⧸ ℤ u j` (`TauCeti.Toric.IsDelzant.isDelzant_face`), with one facet
  for each facet `m` of `Δ` meeting `F j`. Send each generator `D m` of its facet ring to `D m`.
  Then `p ↦ D j p` is well defined on its facet ring: `D j` times a nonface monomial of `F j` is a
  nonface monomial of `Δ`, `D j` times a linear relation of `N ⧸ ℤ u j` differs from a linear
  relation of `N` by multiples of `D j D l` with `F j ∩ F l = ∅`, and these vanish.
* **The point class of a facet.** At a vertex `v` of `Δ` on `F j`, `D j` times the monomial of the
  facets of `F j` through `v` is the monomial of the facets of `Δ` through `v`, so the point class
  of `F j` goes to the point class of `Δ`.
* **The facet step.** Translating to a point of `F j`, `h` has no `D j` term, and multiplied by
  `D j` only the terms of the facets meeting `F j` survive; these form the class `h` of `F j`. So
  the volume identity of `F j`, in rank `n - 1`, gives `D j hⁿ⁻¹ = (n - 1)! vol(F j) pt`
  (`TauCeti.Toric.IsDelzant.mk_X_mul_mk_neg_supportClass_pow`), where `vol(F j)` is the
  lattice-normalized volume of `F j` in `N ⧸ ℤ u j`. It is the Lebesgue measure of `F j` in the
  coordinates `⟨·, b (k + 1)⟩` of its hyperplane, for an integral basis `b` with `b 0 = u j`.
* **The pyramids.** For a point `x₀` inside `Δ`, at lattice distances `d j = ⟨x₀, u j⟩ - c j > 0`
  from the facets, `h = ∑ j, d j D j`, so `hⁿ = ∑ j, d j (n - 1)! vol(F j) pt`. The polytope is the
  union of the pyramids with apex `x₀` over its facets, overlapping in a null set, and the pyramid
  over `F j` has volume `d j vol(F j) / n`
  (`TauCeti.Toric.dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin`,
  `TauCeti.Toric.dualMeasure_convexJoin_facetFace_eq_mul_volume`). Hence `hⁿ = n! vol(Δ) pt`.

In rank zero the polytope is a point, of volume one, and its point class is `1`.

## Main results

* `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`: the volume identity `hⁿ = n! vol(Δ) pt` for
  every Delzant polytope.
* `TauCeti.Toric.IsDelzant.mk_X_mul_mk_neg_supportClass_pow`: the facet step
  `D j hⁿ⁻¹ = (n - 1)! vol(F j) pt`.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 5.2 (the cohomology ring) and 5.3 (the volume of a polytope as
  an intersection number).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

open Module Set MvPolynomial MeasureTheory
open scoped Nat ENNReal

namespace TauCeti.Toric

section Facet

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {k : Type*} [CommRing k]

/-! ### Multiplication by a divisor -/

omit [Fintype ι] in
/-- A facet `l ≠ j` which does not meet the facet `j` forms a nonface `{l, j}` with it. -/
private theorem isNonface_pair_of_notMem_faceFacets [DecidableEq ι] {j l : ι}
    (hl : l ∉ faceFacets i u c {j}) (hlj : l ≠ j) : IsNonface i u c {l, j} := by
  refine isNonface_def.2 fun x hx hsub ↦
    hl (mem_faceFacets.2 ⟨by simpa using hlj, x, mem_facetFace.2 ⟨hx, ?_⟩⟩)
  intro m hm
  exact mem_activeSet_facetPairing.1 (hsub (by simpa [Finset.coe_insert] using hm))

/-- Multiplying by `D j` kills the generators of the facets not meeting the facet `j`: for
coefficients `a` with `a j = 0`, the products of `D j` with `∑ l, a l D l` and with its part
`∑_{m ∈ faceFacets} a m D m` over the facets meeting `j` agree in the facet ring. -/
private theorem X_mul_sum_sub_X_mul_rename_mem {j : ι} [Fintype (faceFacets i u c {j})]
    (a : ι → k) (ha : a j = 0) :
    X j * ∑ l, C (a l) * X l -
        X j * rename Subtype.val (∑ m : faceFacets i u c {j}, C (a m) * X m) ∈
      facetIdeal i u c k := by
  classical
  have hr : rename Subtype.val (∑ m : faceFacets i u c {j}, C (a m) * X m) =
      ∑ l ∈ Finset.univ.filter (· ∈ faceFacets i u c {j}), C (a l) * X l := by
    simp only [map_sum, map_mul, rename_C, rename_X]
    exact (Finset.sum_subtype _ (fun l ↦ by simp) fun l ↦ C (a l) * X l).symm
  rw [hr, ← mul_sub,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ faceFacets i u c {j}),
    add_sub_cancel_left, Finset.mul_sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  have hlF : l ∉ faceFacets i u c {j} := (Finset.mem_filter.1 hl).2
  by_cases hlj : l = j
  · subst hlj
    simp [ha]
  · rw [mul_left_comm, mul_comm (X j), ← Finset.prod_pair hlj]
    exact Ideal.mul_mem_left _ _ (stanleyReisnerIdeal_le_facetIdeal i u c k
      (isNonface_pair_of_notMem_faceFacets hlF hlj).prod_mem_stanleyReisnerIdeal)

/-! ### The facet ring of a facet -/

section Face

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'} {j : ι} {x₀ : StrongDual ℝ V}

/-- **Multiplication by a divisor factors through the facet ring of the facet.** Present the
facet `F j` in a quotient lattice as in `TauCeti.Toric.facetFace_eq_image_facetPolyhedron`, with
normals `f (u m)` and support constants `c m - ⟨x₀, u m⟩` for the facets `m` meeting it. For every
`p` in the ideal of that presentation, `D j` times the image of `p` under `D m ↦ D m` lies in the
ideal of `Δ`. -/
private theorem X_mul_rename_mem_facetIdeal [Fintype (faceFacets i u c {j})]
    [FiniteDimensional ℝ V'] (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}))
    (hF : (facetFace i u c {j}).Nonempty) (hx₀ : x₀ (i (u j)) = c j)
    {p : MvPolynomial (faceFacets i u c {j}) k}
    (hp : p ∈ facetIdeal i' (fun m : faceFacets i u c {j} ↦ f (u m))
      (fun m ↦ c m - x₀ (i (u m))) k) :
    X j * rename Subtype.val p ∈ facetIdeal i u c k := by
  classical
  suffices h : facetIdeal i' (fun m : faceFacets i u c {j} ↦ f (u m))
      (fun m ↦ c m - x₀ (i (u m))) k ≤
        Ideal.comap (rename (R := k) (Subtype.val : faceFacets i u c {j} → ι))
          ((facetIdeal i u c k).colon {X j}) by
    simpa [Submodule.mem_colon_singleton, mul_comm] using h hp
  rw [facetIdeal_le_iff, stanleyReisnerIdeal_le_iff, linearRelationIdeal_le_iff]
  refine ⟨fun s hs ↦ ?_, fun w ↦ ?_⟩
  · -- `D j` times the monomial of a nonface of the facet is the monomial of a nonface of `Δ`.
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, map_prod]
    simp only [AlgHom.coe_toRingHom, rename_X]
    have hj : j ∉ s.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.subtype_apply, not_exists, not_and]
      exact fun m _ hm ↦ notMem_of_mem_faceFacets m.property (mem_singleton_iff.2 hm)
    rw [show ∏ m ∈ s, (X (m : ι) : MvPolynomial ι k) =
        ∏ l ∈ s.map (Function.Embedding.subtype _), X l by rw [Finset.prod_map]; rfl,
      mul_comm, ← Finset.prod_insert hj]
    refine stanleyReisnerIdeal_le_facetIdeal i u c k (IsNonface.prod_mem_stanleyReisnerIdeal ?_)
    refine isNonface_def.2 fun x hx hsub ↦ ?_
    have hxF : x ∈ facetFace i u c {j} := mem_facetFace.2 ⟨hx, fun l hl ↦
      mem_activeSet_facetPairing.1 (hsub (by simp [mem_singleton_iff.1 hl]))⟩
    obtain ⟨y, hy, rfl⟩ := facetFace_eq_image_facetPolyhedron hfg
      (fun l hl ↦ by rw [mem_singleton_iff.1 hl]; exact hf) hg hF
        (fun l hl ↦ by rw [mem_singleton_iff.1 hl]; exact hx₀) ▸ hxF
    refine isNonface_def.1 hs y hy fun m hm ↦ ?_
    rw [activeSet_facetPairing_face hfg]
    exact hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hm)))
  · -- `D j` times a linear relation of the facet is `D j` times a linear relation of `Δ`.
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, linearRelation_def]
    have h₁ := X_mul_sum_sub_X_mul_rename_mem (i := i) (u := u) (c := c) (j := j)
      (a := fun l ↦ w (f (u l))) (by simp only [hf, map_zero])
    have h₂ : X j * linearRelation u k (w.comp f) ∈ facetIdeal i u c k :=
      Ideal.mul_mem_left _ _ (linearRelationIdeal_le_facetIdeal i u c k
        (linearRelation_mem_linearRelationIdeal u k _))
    rw [linearRelation_def] at h₂
    simp only [AddMonoidHom.coe_comp, Function.comp_apply] at h₂
    simpa only [sub_sub_cancel, AlgHom.coe_toRingHom] using sub_mem h₂ h₁

omit [Fintype ι] in
/-- Presenting the facet `j` with base point `v`, the facets of the presentation through the
origin are the facets of `Δ` through `v`. -/
private theorem activeSet_face_zero (hfg : ∀ n, g (i n) = i' (f n)) (v : StrongDual ℝ V) :
    activeSet (facetPairing i' fun m : faceFacets i u c {j} ↦ f (u m))
        (fun m ↦ c m - v (i (u m))) 0 =
      Subtype.val ⁻¹' activeSet (facetPairing i u) c v := by
  rw [activeSet_facetPairing_face hfg, ContinuousLinearMap.zero_comp, add_zero]

omit [Fintype ι] in
/-- The facets meeting the facet `j` through a point `v` of it are the facets of `Δ` through `v`
other than `j`. -/
private theorem image_val_preimage_activeSet {v : StrongDual ℝ V}
    (hv : v ∈ facetFace i u c {j}) :
    Subtype.val '' (Subtype.val ⁻¹' activeSet (facetPairing i u) c v :
      Set (faceFacets i u c {j})) = activeSet (facetPairing i u) c v \ {j} := by
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  ext l
  exact ⟨fun hl ↦ ⟨hl.1, notMem_of_mem_faceFacets hl.2⟩,
    fun hl ↦ ⟨hl.1, mem_faceFacets_of_mem_activeSet hv hl.1 hl.2⟩⟩

omit [Fintype ι] in
/-- **A vertex on a facet is a vertex of the facet.** Presenting the facet `j` with base point a
vertex `v` of `Δ` on it, the origin is a vertex of the presentation. -/
private theorem zero_mem_extremePoints_face [Finite ι] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ V']
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0) (hgs : Function.Surjective g)
    {v : StrongDual ℝ V} (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hjv : j ∈ activeSet (facetPairing i u) c v) :
    (0 : StrongDual ℝ V') ∈ (facetPolyhedron i' (fun m : faceFacets i u c {j} ↦ f (u m))
      fun m ↦ c m - v (i (u m))).extremePoints ℝ := by
  have hvF : v ∈ facetFace i u c {j} := mem_facetFace.2 ⟨hv.1, fun l hl ↦
    mem_activeSet_facetPairing.1 (mem_singleton_iff.1 hl ▸ hjv)⟩
  obtain ⟨hvP, hspan⟩ := mem_extremePoints_facetPolyhedron_iff_span_eq_top.1 hv
  refine mem_extremePoints_facetPolyhedron_iff_span_eq_top.2
    ⟨mem_facetPolyhedron.2 fun m ↦ by simpa using mem_facetPolyhedron.1 hvP m, ?_⟩
  -- The normals of the facets of the presentation through the origin are the images under `g`
  -- of the normals of the facets of `Δ` through `v` other than `j`.
  have himage : (fun m : faceFacets i u c {j} ↦ i' (f (u m))) ''
      activeSet (facetPairing i' fun m : faceFacets i u c {j} ↦ f (u m))
        (fun m ↦ c m - v (i (u m))) 0 =
      (g.toLinearMap ∘ fun l ↦ i (u l)) '' (activeSet (facetPairing i u) c v \ {j}) := by
    rw [activeSet_face_zero hfg, ← image_val_preimage_activeSet hvF, image_image]
    simp [hfg]
  rw [himage]
  exact Submodule.span_image_comp_sdiff_eq_top hspan hgs fun l hl ↦ by
    simp [mem_singleton_iff.1 hl, hfg, hf]

omit [Fintype ι] in
/-- **The point class of a facet.** Presenting the facet `j` with base point a vertex `v` of `Δ`
on it, `D j` times the monomial of the facets of the presentation through the origin is the
monomial of the facets of `Δ` through `v`. -/
private theorem X_mul_rename_activeMonomial_face [Finite ι] (hfg : ∀ n, g (i n) = i' (f n))
    {v : StrongDual ℝ V} (hvF : v ∈ facetFace i u c {j})
    (hjv : j ∈ activeSet (facetPairing i u) c v) :
    X j * rename Subtype.val (activeMonomial i' (fun m : faceFacets i u c {j} ↦ f (u m))
      (fun m ↦ c m - v (i (u m))) k 0) = activeMonomial i u c k v := by
  classical
  rw [activeMonomial_eq_X_mul_prod hjv, activeMonomial_def, map_prod]
  congr 1
  simp only [rename_X]
  rw [← Finset.prod_image (g := Subtype.val) fun _ _ _ _ h ↦ Subtype.val_injective h]
  congr 1
  ext l
  rw [Finset.mem_image, Finite.mem_toFinset, ← image_val_preimage_activeSet hvF,
    ← activeSet_face_zero hfg]
  simp

omit [Fintype ι] in
/-- **The volume of a facet.** Read in the coordinates `⟨·, b (k + 1)⟩` of its hyperplane, the
facet `F j` has the lattice-normalized volume of its quotient presentation, when the integral
basis `b'` of the quotient lattice is the image of the last vectors of `b`. -/
private theorem volume_image_facetFace_eq_dualMeasure [Finite ι] [FiniteDimensional ℝ V']
    [MeasurableSpace (StrongDual ℝ V')] [BorelSpace (StrongDual ℝ V')] {n : ℕ}
    (hi' : IsIntegralLattice i') (b : Basis (Fin (n + 1)) ℤ N) (b' : Basis (Fin n) ℤ N')
    (hb' : ∀ k, b' k = f (b k.succ)) (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}))
    (hF : (facetFace i u c {j}).Nonempty) (hx₀ : x₀ (i (u j)) = c j) :
    volume ((fun y (k : Fin n) ↦ y (i (b k.succ))) '' facetFace i u c {j}) =
      hi'.dualMeasure (facetPolyhedron i' (fun m : faceFacets i u c {j} ↦ f (u m))
        fun m ↦ c m - x₀ (i (u m))) := by
  set E := (hi'.dualBasis b').equivFun
  -- In the coordinates of `F j`, the point `x₀ + y ∘ g` is a translate of the dual coordinates
  -- of `y` for `b'`.
  have hcomp : (fun y : StrongDual ℝ V' ↦ fun k : Fin n ↦ (x₀ + y.comp g) (i (b k.succ))) =
      (fun z ↦ (fun k : Fin n ↦ x₀ (i (b k.succ))) + z) ∘ E := by
    ext y k
    simp [E, hb', hfg]
  rw [facetFace_eq_image_facetPolyhedron hfg (fun l hl ↦ by rw [mem_singleton_iff.1 hl]; exact hf)
      hg hF (fun l hl ↦ by rw [mem_singleton_iff.1 hl]; exact hx₀), image_image, hcomp,
    image_comp, image_add_left, measure_preimage_add,
    ← hi'.dualMeasure_preimage_dualBasis_equivFun b', preimage_image_eq _ E.injective]

end Face

/-- Multiplying by `D j` only sees the facets meeting `j`: for coefficients `a` with `a j = 0`,
`D j (∑ l, a l D l) ^ n` is `D j` times the image of `(∑_{m ∈ faceFacets} a m D m) ^ n` in the facet
ring. -/
private theorem mk_X_mul_pow_eq {j : ι} [Fintype (faceFacets i u c {j})] (a : ι → k)
    (ha : a j = 0) (n : ℕ) :
    Ideal.Quotient.mk (facetIdeal i u c k) (X j) *
        Ideal.Quotient.mk (facetIdeal i u c k) (∑ l, C (a l) * X l) ^ n =
      Ideal.Quotient.mk (facetIdeal i u c k)
        (X j * rename Subtype.val ((∑ m : faceFacets i u c {j}, C (a m) * X m) ^ n)) := by
  set mk := Ideal.Quotient.mk (facetIdeal i u c k)
  set P := mk (∑ l, C (a l) * X l)
  set R := mk (rename Subtype.val (∑ m : faceFacets i u c {j}, C (a m) * X m))
  have hPR : mk (X j) * (P - R) = 0 := by
    rw [mul_sub, ← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact X_mul_sum_sub_X_mul_rename_mem a ha
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow P R n
  rw [map_mul, map_pow, map_pow, ← sub_eq_zero, ← mul_sub, hq, ← mul_assoc, hPR, zero_mul]

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'} {j : ι} {x₀ : StrongDual ℝ V} in
/-- Two polynomials with the same class in the facet ring of the facet `j` have images with the
same products with `D j` in the facet ring of `Δ`. -/
private theorem mk_X_mul_rename_eq [Fintype (faceFacets i u c {j})] [FiniteDimensional ℝ V']
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}))
    (hF : (facetFace i u c {j}).Nonempty) (hx₀ : x₀ (i (u j)) = c j)
    {p q : MvPolynomial (faceFacets i u c {j}) k}
    (hpq : Ideal.Quotient.mk (facetIdeal i' (fun m : faceFacets i u c {j} ↦ f (u m))
      (fun m ↦ c m - x₀ (i (u m))) k) p = Ideal.Quotient.mk _ q) :
    Ideal.Quotient.mk (facetIdeal i u c k) (X j * rename Subtype.val p) =
      Ideal.Quotient.mk (facetIdeal i u c k) (X j * rename Subtype.val q) := by
  rw [Ideal.Quotient.eq] at hpq ⊢
  rw [← mul_sub, ← map_sub]
  exact X_mul_rename_mem_facetIdeal hfg hf hg hF hx₀ hpq

variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'} {j : ι} in
/-- **From the facet ring of a facet to the facet ring of `Δ`.** Present the facet `j` of a
Delzant polytope `Δ` with base point a vertex `v` on it, in a quotient lattice as in
`TauCeti.Toric.IsDelzant.isDelzant_face`. If `(-∑ m, c m D m) ^ n = r pt` in the facet ring of the
presentation, then `D j (-∑ l, c l D l) ^ n = r pt` in the facet ring of `Δ`. -/
private theorem IsDelzant.mk_X_mul_pow_eq_smul_of_face [Fintype (faceFacets i u c {j})]
    [FiniteDimensional ℝ V'] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
    (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}))
    (hgs : Function.Surjective g) {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hjv : j ∈ activeSet (facetPairing i u) c v)
    (hΔ' : IsDelzant i' (fun m : faceFacets i u c {j} ↦ f (u m)) fun m ↦ c m - v (i (u m)))
    (hi' : IsIntegralLattice i') {n : ℕ} {r : ℝ}
    (h : Ideal.Quotient.mk (facetIdeal i' (fun m : faceFacets i u c {j} ↦ f (u m))
      (fun m ↦ c m - v (i (u m))) ℝ)
        (-supportClass fun m : faceFacets i u c {j} ↦ c m - v (i (u m))) ^ n =
        r • hΔ'.pointClass ℝ hi') :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (X j) *
        Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ n =
      r • hΔ.pointClass ℝ hi := by
  have := hi.finiteDimensional
  have hx₀ : v (i (u j)) = c j := mem_activeSet_facetPairing.1 hjv
  have hvF : v ∈ facetFace i u c {j} := mem_facetFace.2 ⟨hv.1, fun l hl ↦ by
    rw [mem_singleton_iff.1 hl]; exact hx₀⟩
  -- Read the point class of the presentation at the origin, the vertex `v`.
  rw [← hΔ'.mk_activeMonomial_eq_pointClass hi' ⟨0, zero_mem_extremePoints_face hfg hf hgs hv hjv⟩,
    ← Ideal.Quotient.mkₐ_eq_mk ℝ, ← map_pow, ← map_smul] at h
  -- Move `-∑ l, c l D l` to the base point `v`, where its coefficient on `D j` vanishes.
  set a : ι → ℝ := fun l ↦ v (i (u l)) - c l
  have hc : Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) =
      Ideal.Quotient.mk (facetIdeal i u c ℝ) (∑ l, C (a l) * X l) := by
    rw [mk_neg_supportClass_eq_sum_smul v, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [C_mul', ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]
  have hc' : ∑ m : faceFacets i u c {j}, C (a m) * X m =
      -supportClass fun m : faceFacets i u c {j} ↦ c m - v (i (u m)) := by
    simp only [a, supportClass_def, map_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hc, mk_X_mul_pow_eq a (sub_eq_zero.2 hx₀), hc', mk_X_mul_rename_eq hfg hf hg ⟨v, hvF⟩ hx₀ h,
    map_smul, mul_smul_comm, ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul, Ideal.Quotient.mkₐ_eq_mk,
    X_mul_rename_activeMonomial_face hfg hvF hjv, hΔ.mk_activeMonomial_eq_pointClass hi ⟨v, hv⟩]

end Facet

/-! ### The volume identity -/

section Volume

universe uι uN uV

variable {ι : Type uι} {N : Type uN} {V : Type uV} [Fintype ι] [AddCommGroup N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

omit [Fintype ι] in
/-- Every facet of a Delzant polytope in a lattice of rank `n + 1` has its normal as the first
vector of an integral basis indexed by `Fin (n + 1)`, as at every vertex on it. -/
private theorem IsDelzant.exists_basis_apply_zero [Finite ι] (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) {n : ℕ} (hn : finrank ℝ V = n + 1) (j : ι) :
    ∃ b : Basis (Fin (n + 1)) ℤ N, b 0 = u j := by
  classical
  have := hi.finiteDimensional
  obtain ⟨v, hv, hjv⟩ := hΔ.exists_mem_extremePoints_mem_activeSet j
  set hb := hΔ.isSmoothVertex v hv
  have := Fintype.ofFinite (activeSet (facetPairing i u) c v)
  have hcard : Fintype.card (activeSet (facetPairing i u) c v) = n + 1 := by
    rw [← Module.finrank_eq_card_basis hb.basis, hi.finrank_eq, hn]
  set e₀ := Fintype.equivFinOfCardEq hcard
  set e := e₀.trans (Equiv.swap (e₀ ⟨j, hjv⟩) 0)
  have he : e ⟨j, hjv⟩ = 0 := by simp [e]
  refine ⟨hb.basis.reindex e, ?_⟩
  rw [Basis.reindex_apply, ← he, Equiv.symm_apply_apply, hb.basis_apply]

omit [Fintype ι] in
/-- Modulo the line of the normal `u j`, the first vector of an integral basis `b` of a lattice of
rank `n + 1`, the ambient space has dimension `n`. -/
private theorem finrank_quotient_span_singleton (hi : IsIntegralLattice i) {n : ℕ}
    (b : Basis (Fin (n + 1)) ℤ N) {j : ι} (hb : b 0 = u j) :
    finrank ℝ (V ⧸ (ℝ ∙ i (u j))) = n := by
  have := hi.finiteDimensional
  have h₁ := (ℝ ∙ i (u j)).finrank_quotient_add_finrank
  have h₂ : finrank ℝ (ℝ ∙ i (u j)) = 1 := finrank_span_singleton fun h ↦
    b.ne_zero 0 (hi.injective (by rw [hb, h, map_zero]))
  have h₃ : finrank ℝ V = n + 1 := by
    rw [← hi.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  omega

/-- The volume identity in rank `n`, for the Delzant polytopes in the given universes. -/
private def VolumeIdentity (n : ℕ) : Prop :=
  ∀ {ι : Type uι} {N : Type uN} {V : Type uV} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
    {i : N →+ V} {u : ι → N} {c : ι → ℝ} (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i),
    finrank ℝ V = n →
      Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ n =
        (n ! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) • hΔ.pointClass ℝ hi

/-- **The facet step.** If the volume identity holds in rank `n`, then for a Delzant polytope of
rank `n + 1` and an integral basis `b` whose first vector is the normal of the facet `j`,
`D j (-∑ l, c l D l) ^ n = n! vol(F j) pt`, with `vol(F j)` the Lebesgue measure of the facet in
the coordinates `⟨·, b (k + 1)⟩` of its hyperplane. -/
private theorem IsDelzant.mk_X_mul_pow_of_volumeIdentity {n : ℕ}
    (IH : VolumeIdentity.{uι, uN, uV} n) (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
    (b : Basis (Fin (n + 1)) ℤ N) {j : ι} (hb : b 0 = u j) :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (X j) *
        Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ n =
      (n ! * (volume ((fun y (k : Fin n) ↦ y (i (b k.succ))) '' facetFace i u c {j})).toReal) •
        hΔ.pointClass ℝ hi := by
  classical
  have := hi.finiteDimensional
  -- A vertex `v` of `Δ` on the facet `j`, the base point of the presentation of the facet.
  obtain ⟨v, hv, hjv⟩ := hΔ.exists_mem_extremePoints_mem_activeSet j
  have hx₀ : v (i (u j)) = c j := mem_activeSet_facetPairing.1 hjv
  have hx₀' : ∀ l ∈ ({j} : Set ι), v (i (u l)) = c l := fun l hl ↦ by
    rw [mem_singleton_iff.1 hl]; exact hx₀
  have hF : (facetFace i u c {j}).Nonempty := ⟨v, mem_facetFace.2 ⟨hv.1, hx₀'⟩⟩
  -- The quotient lattice `N ⧸ ℤ u j` in the quotient space `V ⧸ ℝ i (u j)`.
  set L : Submodule ℝ V := ℝ ∙ i (u j)
  have : IsClosed (L : Set V) := L.isClosed_of_finiteDimensional
  set H := (Submodule.span ℤ (u '' {j})).toAddSubgroup
  set g : V →L[ℝ] V ⧸ L := LinearMap.toContinuousLinearMap L.mkQ
  have hH : H ≤ ((g : V →ₗ[ℝ] V ⧸ L).toAddMonoidHom.comp i).ker := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (by simpa [H] using hx)
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply, map_zsmul,
      LinearMap.toAddMonoidHom_coe, LinearMap.coe_toContinuousLinearMap, g]
    rw [Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), smul_zero]
  set i' : N ⧸ H →+ V ⧸ L := QuotientAddGroup.lift H _ hH
  set f : N →+ N ⧸ H := QuotientAddGroup.mk' H
  have hfg (x : N) : g (i x) = i' (f x) := rfl
  have hf₀ : f (u j) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (Submodule.subset_span (mem_image_of_mem u rfl))
  have hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}) := by
    simp [g, L, image_singleton]
  have hgs : Function.Surjective g := L.mkQ_surjective
  have hΔ' := hΔ.isDelzant_face hi hfg (QuotientAddGroup.ker_mk' H)
    (QuotientAddGroup.mk'_surjective H) hg hgs hF hx₀'
  have hi' := hΔ.isIntegralLattice_face hi hfg (QuotientAddGroup.ker_mk' H)
    (QuotientAddGroup.mk'_surjective H) hg hgs hF
  let : MeasurableSpace (StrongDual ℝ (V ⧸ L)) := borel _
  have : BorelSpace (StrongDual ℝ (V ⧸ L)) := ⟨rfl⟩
  let := Fintype.ofFinite (faceFacets i u c {j})
  -- The volume identity of the facet, with its point class read at the origin, the vertex `v`.
  have hfs : Function.Surjective f.toIntLinearMap := QuotientAddGroup.mk'_surjective H
  obtain ⟨b', hb'⟩ := b.exists_basis_apply_eq_apply_succ (by
    rw [AddMonoidHom.coe_toIntLinearMap_ker, QuotientAddGroup.ker_mk', hb, ← image_singleton,
      Submodule.toAddSubgroup_toIntSubmodule]) hfs
  have hIH := IH hΔ' hi' (finrank_quotient_span_singleton hi b hb)
  rw [← volume_image_facetFace_eq_dualMeasure hi' b b' hb' hfg hf₀ hg hF hx₀] at hIH
  exact hΔ.mk_X_mul_pow_eq_smul_of_face hi hfg hf₀ hg hgs hv hjv hΔ' hi' hIH

/-- **Rank zero.** A Delzant polytope in a lattice of rank zero is a point, of volume one, through
which no facet passes, so its point class is `1`. -/
private theorem volumeIdentity_zero : VolumeIdentity.{uι, uN, uV} 0 := by
  intro ι N V _ _ _ _ _ _ i u c hΔ hi hn
  classical
  have := hi.finiteDimensional
  have := hi.free
  have := hi.finite
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  -- No facet passes through a vertex, since the normals there form a basis of `N = 0`.
  obtain ⟨v, hv⟩ := hΔ.extremePoints_nonempty
  have := Fintype.ofFinite (activeSet (facetPairing i u) c v)
  have hcard : Fintype.card (activeSet (facetPairing i u) c v) = 0 := by
    rw [← Module.finrank_eq_card_basis (hΔ.isSmoothVertex v hv).basis, hi.finrank_eq, hn]
  have hA : activeSet (facetPairing i u) c v = ∅ :=
    Set.isEmpty_coe_sort.1 (Fintype.card_eq_zero_iff.1 hcard)
  have hpt : hΔ.pointClass ℝ hi = 1 := by
    rw [← hΔ.mk_activeMonomial_eq_pointClass hi ⟨v, hv⟩,
      activeMonomial_eq_prod (F := ∅) (by simp [hA]), Finset.prod_empty, map_one]
  -- The polytope is the whole zero-dimensional space `V*`, of volume one.
  have : Subsingleton V := Module.finrank_zero_iff.1 hn
  have : Subsingleton (StrongDual ℝ V) := ⟨fun x y ↦ ContinuousLinearMap.ext fun w ↦ by
    rw [Subsingleton.elim w 0, map_zero, map_zero]⟩
  let b := Module.finBasisOfFinrankEq ℤ N (hi.finrank_eq.trans hn)
  have hvol : hi.dualMeasure (facetPolyhedron i u c) = 1 := by
    rw [hΔ.nonempty.eq_univ, ← preimage_univ (f := (hi.dualBasis b).equivFun),
      hi.dualMeasure_preimage_dualBasis_equivFun, volume_pi, Measure.pi_univ]
    simp
  rw [hpt, hvol, ENNReal.toReal_one, one_smul]

/-- **From rank `n` to rank `n + 1`.** Cut `Δ` into the pyramids over its facets with apex an
interior point `x₀`. Writing `-∑ l, c l D l = ∑ j, d j D j` with the lattice distances
`d j = ⟨x₀, u j⟩ - c j` from `x₀` to the facets, the facet step gives
`(-∑ l, c l D l) ^ (n + 1) = ∑ j, d j n! vol(F j) pt`, and the pyramid over `F j` has volume
`d j vol(F j) / (n + 1)`. -/
private theorem volumeIdentity_succ {n : ℕ} (IH : VolumeIdentity.{uι, uN, uV} n) :
    VolumeIdentity.{uι, uN, uV} (n + 1) := by
  intro ι N V _ _ _ _ _ _ i u c hΔ hi hn
  classical
  have := hi.finiteDimensional
  choose b hb using hΔ.exists_basis_apply_zero hi hn
  -- An apex `x₀` on none of the facets, at lattice distance `d j > 0` from the facet `j`.
  obtain ⟨x₀, hx₀P, hx₀⟩ := hΔ.exists_activeSet_eq_empty hi.injective
  have hlt (l : ι) : c l < x₀ (i (u l)) := (mem_facetPolyhedron.1 hx₀P l).lt_of_ne fun h ↦ by
    simpa [hx₀] using (mem_activeSet_facetPairing.2 h.symm : l ∈ activeSet (facetPairing i u) c x₀)
  set d : ι → ℝ := fun l ↦ x₀ (i (u l)) - c l
  have hd (l : ι) : 0 < d l := sub_pos.2 (hlt l)
  -- The volumes of the facets, read in their hyperplanes, are finite.
  set w : ι → ℝ≥0∞ := fun j ↦
    volume ((fun y (k : Fin n) ↦ y (i (b j k.succ))) '' facetFace i u c {j})
  have hw (j : ι) : w j ≠ ⊤ :=
    ((hΔ.isCompact.of_isClosed_subset (isClosed_facetFace _)
      (facetFace_subset_facetPolyhedron _)).image
        (continuous_pi fun _ ↦ continuous_eval_const _)).measure_lt_top.ne
  -- There are facets, since the lattice basis given by the normals at a vertex is nonempty.
  obtain ⟨v₀, hv₀⟩ := hΔ.extremePoints_nonempty
  have : Nontrivial N :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [hi.finrank_eq, hn]; omega)
  obtain ⟨⟨j₀, -⟩⟩ := (hΔ.isSmoothVertex v₀ hv₀).basis.index_nonempty
  have : Nonempty ι := ⟨j₀⟩
  have hvol : hi.dualMeasure (facetPolyhedron i u c) =
      ∑ j, ENNReal.ofReal (d j / (n + 1)) * w j := by
    rw [dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin hi hΔ.isBounded hΔ.irredundant
      hlt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dualMeasure_convexJoin_facetFace_eq_mul_volume hi (b j) (hb j) x₀, abs_of_pos (hd j)]
  have hpow : Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ (n + 1) =
      (∑ j, d j * (n ! * (w j).toReal)) • hΔ.pointClass ℝ hi := by
    rw [pow_succ']
    nth_rw 1 [mk_neg_supportClass_eq_sum_smul x₀]
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, hΔ.mk_X_mul_pow_of_volumeIdentity IH hi (b j) (hb j), smul_smul]
  rw [hpow, hvol, ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw j),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos (hd j) (by positivity)).le]
  push_cast [Nat.factorial_succ]
  field_simp

/-- The volume identity holds in every rank. -/
private theorem volumeIdentity (n : ℕ) : VolumeIdentity.{uι, uN, uV} n := by
  induction n with
  | zero => exact volumeIdentity_zero
  | succ n IH => exact volumeIdentity_succ IH

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- **The volume identity for a Delzant polytope.** For a Delzant polytope `Δ` in an integral
lattice of rank `n`, the class `-∑ j, c j D j` of the facet ring satisfies
`(-∑ j, c j D j) ^ n = n! vol(Δ) pt`, for the lattice-normalized measure and the point class `pt`.
On the symplectic toric manifold of `Δ`, where `-2π ∑ j, c j D j` is the class of the symplectic
form, this says that its symplectic volume `∫ ωⁿ / n!` is `(2π)ⁿ vol(Δ)`. -/
theorem IsDelzant.mk_neg_supportClass_pow [MeasurableSpace (StrongDual ℝ V)]
    [BorelSpace (StrongDual ℝ V)] :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ finrank ℝ V =
      ((finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) •
        hΔ.pointClass ℝ hi :=
  volumeIdentity _ hΔ hi rfl

/-- **The class `-∑ l, c l D l` restricted to a facet.** Let `Δ` be a Delzant polytope in an
integral lattice of rank `n + 1`, and `b` an integral basis whose first vector is the normal
`u j` of the facet `F j`. In the facet ring, `D j (-∑ l, c l D l) ^ n = n! vol(F j) pt`, where
`vol(F j)` is the Lebesgue measure of the facet read in the coordinates `⟨·, b (k + 1)⟩` of its
hyperplane, the lattice-normalized volume of `F j` as a Delzant polytope of the quotient lattice
`N ⧸ ℤ u j`. On the symplectic toric manifold of `Δ` this is the symplectic volume of the divisor
over `F j`. -/
theorem IsDelzant.mk_X_mul_mk_neg_supportClass_pow {n : ℕ} (b : Basis (Fin (n + 1)) ℤ N) {j : ι}
    (hb : b 0 = u j) :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (X j) *
        Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ n =
      (n ! * (volume ((fun y (k : Fin n) ↦ y (i (b k.succ))) '' facetFace i u c {j})).toReal) •
        hΔ.pointClass ℝ hi :=
  hΔ.mk_X_mul_pow_of_volumeIdentity (volumeIdentity n) hi b hb

end Volume

end TauCeti.Toric
