/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.Facet
public import TauCeti.Geometry.Toric.Delzant.Volume

/-!
# The class of a divisor of a Delzant polygon

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polygon, a Delzant polytope in a lattice of
rank two, and let `FacetRing i u c ℝ = ℝ[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the presentation of the cohomology ring of its toric surface `M_Δ`.
Write `h = -∑ j, c j D j`, the class corresponding to `[ω] / 2π`. This file computes the product of
`h` with each divisor class explicitly, in terms of the lattice length of the corresponding edge of
the polygon: the rank-two case of `D j hⁿ⁻¹ = (n - 1)! vol(F j) pt`
(`TauCeti.Toric.IsDelzant.mk_X_mul_mk_neg_supportClass_pow`), with the volume of the edge `F j`
read off its vertices. The volume identity `h² = 2 vol(Δ) pt` is the rank-two case of the volume
identity of every Delzant polytope (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`). For the
Hirzebruch trapezoids that identity is already known in the explicit presentation
`R[x, y] ⧸ (x², y² + k x y)` of their facet ring, as `(a x + b y)² = 2 (a b - k b² / 2) x y`
(`TauCeti.Toric.sq_smul_add_smul_hirzebruch`); this file restates it in the general form with `pt`
and `vol` (`TauCeti.Toric.mk_neg_supportClass_pow_hirzebruch`).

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

## Main results

* `TauCeti.Toric.IsDelzant.mk_neg_supportClass_mul_mk_X`: for a Delzant polygon, `h D j` is the
  lattice length of the edge `j` times the point class.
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

end IsDelzant

/-- **The volume identity for a Hirzebruch trapezoid.** For `0 < b`, `0 < a` and `k b < a`, the
trapezoid `{0 ≤ x(e₁), 0 ≤ x(e₂) ≤ b, x(e₁) + k x(e₂) ≤ a}`, the moment polygon of the Hirzebruch
surface `H_k`, satisfies `(-∑ j, c j D j) ^ 2 = 2 vol(Δ) pt` in its facet ring, where
`vol(Δ) = a b - k b² / 2` (`TauCeti.Toric.dualMeasure_facetPolyhedron_hirzebruch`). This restates
`TauCeti.Toric.sq_smul_add_smul_hirzebruch`, the same identity in the explicit presentation
`R[x, y] ⧸ (x², y² + k x y)` of the facet ring, in the general form with the point class and the
lattice-normalized measure of `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`.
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
  (isDelzant_hirzebruch hb ha hab).mk_neg_supportClass_pow (isIntegralLattice_intCast 2)

end TauCeti.Toric
