/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.PointClass
public import TauCeti.Geometry.Toric.Delzant.Pyramid
public import TauCeti.Geometry.Toric.Delzant.Volume

/-!
# The volume identity in the facet ring of a Delzant polygon

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polygon, a Delzant polytope in a lattice of
rank two, and let `FacetRing i u c ℝ = ℝ[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the presentation of the cohomology ring of its toric surface `M_Δ`.
Write `h = -∑ j, c j D j`, the class corresponding to `[ω] / 2π`. This file proves the volume
identity

`h² = 2 vol(Δ) pt`

for every Delzant polygon (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_of_finrank_eq_two`),
with `pt` the point class (`TauCeti.Toric.IsDelzant.pointClass`) and `vol` the lattice-normalized
measure. Read on `M_Δ`, it says that the symplectic volume `∫ ω² / 2 = [ω]² / 2` is
`(2π)² vol(Δ)`. In `TauCeti.Geometry.Toric.Delzant.FacetRing.Volume` the identity is proved for
simplices, products and small corner chops. For the Hirzebruch trapezoids it is already known in
the explicit presentation `R[x, y] ⧸ (x², y² + k x y)` of their facet ring, as
`(a x + b y)² = 2 (a b - k b² / 2) x y` (`TauCeti.Toric.sq_smul_add_smul_hirzebruch`). Here it
holds for all polygons; for the Hirzebruch trapezoids this restates that identity in the general
form with `pt` and `vol` (`TauCeti.Toric.mk_neg_supportClass_pow_hirzebruch`).

**The class times a divisor.** Let the facet `j` run from the vertex `v`, where it meets the facet
`m`, to the vertex `w`, where it meets the facet `m'`, and let `t = ⟨w, u m⟩ - c m` be the lattice
length of this edge. Then

`h D j = t pt`

(`TauCeti.Toric.IsDelzant.mk_neg_supportClass_mul_mk_X`). Translating the polygon so that `v` is
the origin does not change `h` (`TauCeti.Toric.mk_supportClass_add`), and makes the support
constants of `j` and `m` vanish. Of the other facets only `m'` meets the facet `j`, so the other
products `D l D j` are monomials of nonfaces and vanish. What remains is
`(⟨v, u m'⟩ - c m') D m' D j`, and `D m' D j` is the monomial of the vertex `w`, the point class.
Finally `⟨v, u m'⟩ - c m' = t`, by the wall relation `⟨ε_m, u m'⟩ = -1` for the edge vector `ε_m`
along which `w = v + t ε_m`.

**The identity.** Choose a point `x₀` on none of the facets, with lattice distances
`d j = ⟨x₀, u j⟩ - c j > 0` to the facets. Translating by `x₀` gives `h = ∑ j, d j D j`, so
`h² = ∑ j, d j (h D j) = (∑ j, d j t j) pt`. On the other side the polygon is the union of the
triangles with apex `x₀` over its edges, overlapping in a null set, and the triangle over the edge
`j` has area `d j t j / 2`
(`TauCeti.Toric.dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin`,
`TauCeti.Toric.IsDelzant.dualMeasure_convexJoin_facetFace`). So `2 vol(Δ) = ∑ j, d j t j`.

## Main results

* `TauCeti.Toric.IsDelzant.mk_neg_supportClass_mul_mk_X`: for a Delzant polygon, `h D j` is the
  lattice length of the edge `j` times the point class.
* `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_of_finrank_eq_two`: the volume identity
  `h² = 2 vol(Δ) pt` for every Delzant polygon.
* `TauCeti.Toric.mk_neg_supportClass_pow_hirzebruch`: the volume identity for the Hirzebruch
  trapezoids, in the general form with the point class and the lattice-normalized measure.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 2.5 (toric surfaces), 5.2 (the cohomology ring) and 5.3 (the
  volume of a polytope as an intersection number).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open Module Set MvPolynomial
open scoped Nat

namespace TauCeti.Toric

variable {ι N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

namespace IsDelzant

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- **The class `-∑ j, c j D j` times a divisor of a polygon.** Let `v` be a vertex of a Delzant
polygon at which the facets `j` and `m` meet, and let `w` be the other end of the edge leaving `v`
off the facet `m`, which runs along the facet `j`. In the facet ring,
`(-∑ l, c l D l) D j = t pt`, where `t = ⟨w, u m⟩ - c m` is the lattice length of the edge `[v, w]`
and `pt` is the point class. On the toric surface this is the symplectic area of the curve over
the edge, divided by `2π`. -/
theorem mk_neg_supportClass_mul_mk_X (hn : finrank ℤ N = 2)
    (v : (facetPolyhedron i u c).extremePoints ℝ) (m : activeSet (facetPairing i u) c v) {j : ι}
    (hj : j ∈ activeSet (facetPairing i u) c v) (hjm : j ≠ m) :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) *
        Ideal.Quotient.mk (facetIdeal i u c ℝ) (X j) =
      ((hΔ.edgeEnd hi v m : StrongDual ℝ V) (i (u m)) - c m) • hΔ.pointClass ℝ hi := by
  classical
  have := hi.finiteDimensional
  set I := facetIdeal i u c ℝ
  set w := hΔ.edgeEnd hi v m
  obtain ⟨m', hm'v, hw⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := v) (j := m)
  have hdiff := (hΔ.isSmoothVertex v v.property).activeSet_sdiff_singleton_eq hn hj m.property hjm
  rw [hdiff] at hw
  have hm'w : m' ∈ activeSet (facetPairing i u) c w := by
    rw [hw]
    exact mem_insert _ _
  have hjm' : j ≠ m' := fun h ↦ hm'v (h ▸ hj)
  -- Translating `v` to the origin, `h = ∑ l, (⟨v, u l⟩ - c l) D l`.
  rw [mk_neg_supportClass_eq_sum_smul (v : StrongDual ℝ V), Finset.sum_mul,
    Finset.sum_eq_single m' (fun l _ hl ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · -- The term of `m'`: `D m' D j` is the monomial of the vertex `w`, and its coefficient is the
    -- lattice length `t`, by the wall relation at `v`.
    have hpt : Ideal.Quotient.mk I (X m') * Ideal.Quotient.mk I (X j) = hΔ.pointClass ℝ hi := by
      rw [← map_mul, ← hΔ.mk_activeMonomial_eq_pointClass hi w,
        activeMonomial_eq_prod (F := {m', j}) (by rw [Finset.coe_pair, hw]),
        Finset.prod_pair hjm'.symm]
    have hwm' : (w : StrongDual ℝ V) (i (u m')) = c m' := mem_activeSet_facetPairing.1 hm'w
    rw [hΔ.coe_edgeEnd_eq_add_smul hi, add_apply, smul_apply,
      hΔ.edgeBasis_apply_eq_neg_one_of_mem_activeSet_edgeEnd hi hm'w hm'v, smul_eq_mul] at hwm'
    rw [smul_mul_assoc, hpt]
    congr 1
    linarith
  · by_cases hlv : l ∈ activeSet (facetPairing i u) c v
    · -- A facet through `v` has support constant zero after the translation.
      rw [mem_activeSet_facetPairing.1 hlv, sub_self, zero_smul, zero_mul]
    · -- Any other facet but `m'` misses the edge `[v, w]`, so `{l, j}` is a nonface.
      have hlw : l ∉ activeSet (facetPairing i u) c w := by
        rw [hw]
        rintro (h | h)
        exacts [hl h, hlv (by rw [mem_singleton_iff.1 h]; exact hj)]
      have hlj : l ≠ j := fun h ↦ hlv (by rw [h]; exact hj)
      have hnf := hΔ.isNonface_insert_of_notMem_activeSet hi hlv hlw (S := {j})
        (by rw [Finset.coe_singleton, hdiff])
      rw [smul_mul_assoc, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.2
        (stanleyReisnerIdeal_le_facetIdeal i u c ℝ (by
          rw [← Finset.prod_pair hlj]
          exact hnf.prod_mem_stanleyReisnerIdeal)), smul_zero]

/-- **The volume identity for a Delzant polygon.** For a Delzant polytope `Δ` in a lattice of rank
two, the class `-∑ j, c j D j` of the facet ring satisfies `(-∑ j, c j D j) ^ 2 = 2 vol(Δ) pt`, for
the lattice-normalized measure and the point class `pt`. On the toric surface of `Δ` this says that
its symplectic volume `∫ ω² / 2 = [ω]² / 2` is `(2π)² vol(Δ)`. -/
theorem mk_neg_supportClass_pow_of_finrank_eq_two [MeasurableSpace (StrongDual ℝ V)]
    [BorelSpace (StrongDual ℝ V)] (hn : finrank ℝ V = 2) :
    Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ finrank ℝ V =
      ((finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) •
        hΔ.pointClass ℝ hi := by
  have := hi.finiteDimensional
  have hn' : finrank ℤ N = 2 := hi.finrank_eq.trans hn
  -- For each facet `j`, a vertex `v j` on it and the other facet `m j` through that vertex.
  have hchoice (j : ι) : ∃ v : (facetPolyhedron i u c).extremePoints ℝ,
      ∃ m : activeSet (facetPairing i u) c v,
        j ∈ activeSet (facetPairing i u) c v ∧ j ≠ m := by
    obtain ⟨v, hv, hj⟩ := hΔ.exists_mem_extremePoints_mem_activeSet j
    obtain ⟨m, hm, hmj⟩ := (hΔ.isSmoothVertex v hv).exists_ne_mem_activeSet (by omega) j
    exact ⟨⟨v, hv⟩, ⟨m, hm⟩, hj, hmj.symm⟩
  choose v m hj hjm using hchoice
  set t : ι → ℝ := fun j ↦ (hΔ.edgeEnd hi (v j) (m j) : StrongDual ℝ V) (i (u (m j))) - c (m j)
  have ht (j : ι) : 0 < t j := sub_pos.2 (hΔ.lt_apply_edgeEnd hi)
  -- An apex `x₀` on none of the facets, at lattice distance `d j > 0` from the facet `j`.
  obtain ⟨x₀, hx₀P, hx₀⟩ := hΔ.exists_activeSet_eq_empty hi.injective
  have hlt (k : ι) : c k < x₀ (i (u k)) := (mem_facetPolyhedron.1 hx₀P k).lt_of_ne fun h ↦ by
    simpa [hx₀] using (mem_activeSet_facetPairing.2 h.symm : k ∈ activeSet (facetPairing i u) c x₀)
  set d : ι → ℝ := fun j ↦ x₀ (i (u j)) - c j
  have hd (j : ι) : 0 < d j := sub_pos.2 (hlt j)
  -- The area is `∑ j, d j t j / 2`, by the decomposition into triangles with apex `x₀`.
  -- There are facets, since the lattice basis given by the normals at a vertex is nonempty.
  obtain ⟨v₀, hv₀⟩ := hΔ.extremePoints_nonempty
  have : Nontrivial N := Module.nontrivial_of_finrank_pos (R := ℤ) (by omega)
  obtain ⟨⟨j₀, -⟩⟩ := (hΔ.isSmoothVertex v₀ hv₀).basis.index_nonempty
  have : Nonempty ι := ⟨j₀⟩
  have hvol : hi.dualMeasure (facetPolyhedron i u c) = ENNReal.ofReal (∑ j, d j * t j / 2) := by
    rw [dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin hi hΔ.isBounded hΔ.irredundant
        hlt,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (div_pos (mul_pos (hd j) (ht j)) two_pos).le]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΔ.dualMeasure_convexJoin_facetFace hi hn' (v j) (m j) (hj j) (hjm j) x₀,
      abs_of_pos (hd j)]
  -- The square is `∑ j, d j (h D j) = (∑ j, d j t j) pt`, translating `x₀` to the origin.
  have hsq : Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ 2 =
      (∑ j, d j * t j) • hΔ.pointClass ℝ hi := by
    rw [sq]
    nth_rw 2 [mk_neg_supportClass_eq_sum_smul x₀]
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, hΔ.mk_neg_supportClass_mul_mk_X hi hn' (v j) (m j) (hj j) (hjm j),
      smul_smul]
  rw [hn, hsq, hvol, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun j _ ↦ (div_pos (mul_pos (hd j) (ht j)) two_pos).le),
    ← Finset.sum_div]
  congr 1
  push_cast [Nat.factorial]
  ring

end IsDelzant

/-- **The volume identity for a Hirzebruch trapezoid.** For `0 < b`, `0 < a` and `k b < a`, the
trapezoid `{0 ≤ x(e₁), 0 ≤ x(e₂) ≤ b, x(e₁) + k x(e₂) ≤ a}`, the moment polygon of the Hirzebruch
surface `H_k`, satisfies `(-∑ j, c j D j) ^ 2 = 2 vol(Δ) pt` in its facet ring, where
`vol(Δ) = a b - k b² / 2` (`TauCeti.Toric.dualMeasure_facetPolyhedron_hirzebruch`). This restates
`TauCeti.Toric.sq_smul_add_smul_hirzebruch`, the same identity in the explicit presentation
`R[x, y] ⧸ (x², y² + k x y)` of the facet ring, in the general form with the point class and the
lattice-normalized measure of `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_of_finrank_eq_two`.
-/
theorem mk_neg_supportClass_pow_hirzebruch {k : ℤ} {a b : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hab : k * b < a) :
    Ideal.Quotient.mk (facetIdeal ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
        (hirzebruchSupport a b) ℝ) (-supportClass (hirzebruchSupport a b)) ^
          finrank ℝ (Fin 2 → ℝ) =
      ((finrank ℝ (Fin 2 → ℝ))! * ((isIntegralLattice_intCast 2).dualMeasure
        (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) (hirzebruchNormal k)
          (hirzebruchSupport a b))).toReal) •
        (isDelzant_hirzebruch hb ha hab).pointClass ℝ (isIntegralLattice_intCast 2) :=
  (isDelzant_hirzebruch hb ha hab).mk_neg_supportClass_pow_of_finrank_eq_two
    (isIntegralLattice_intCast 2) (finrank_fin_fun ℝ)

end TauCeti.Toric
