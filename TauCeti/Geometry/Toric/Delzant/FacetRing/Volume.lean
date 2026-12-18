/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.CornerChop
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Facet
public import TauCeti.Geometry.Toric.Delzant.Volume

import Mathlib.Algebra.BigOperators.Option
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# The volume identity for simplices, and the exceptional divisor of a corner chop

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope of dimension `n` in an integral
lattice, and let `FacetRing i u c ℝ = ℝ[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the presentation of the cohomology ring of the symplectic toric
manifold `M_Δ`. The class `-2π ∑ j, c j D j` corresponds to the class `[ω]` of the reduced
symplectic form, and the degree-`n` part of the facet ring is spanned by the point class `pt`
(`TauCeti.Toric.IsDelzant.pointClass`). Since `M_Δ` has symplectic volume `(2π)ⁿ vol(Δ)`
(`TauCeti.Toric.IsDelzant.liouvilleMeasure_univ_delzantQuotientSymplecticForm`), the expected
identity `∫ ωⁿ / n! = vol(M_Δ)` reads, in the facet ring,

`(-∑ j, c j D j) ^ n = n! vol(Δ) pt`,

with `vol` the lattice-normalized measure (`TauCeti.Toric.IsIntegralLattice.dualMeasure`). It holds
for every Delzant polytope (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`, by induction over the
facets). This file states it for the standard simplices and their products, and computes the
classes of the exceptional divisor of a small corner chop.

* **Simplices.** For the simplex of size `a > 0` in `ℝⁿ`, the polytope of `ℂPⁿ`, the identity is
  `TauCeti.Toric.mk_neg_supportClass_pow_simplex`; there `-∑ j, c j D j` is `a x` for the
  hyperplane class `x` (`TauCeti.Toric.supportClass_simplex`) and the volume is `aⁿ / n!`
  (`TauCeti.Toric.dualMeasure_facetPolyhedron_simplex`). For a product of two simplices, the
  polytope of `ℂPᵐ × ℂPⁿ`, it is `TauCeti.Toric.mk_neg_supportClass_pow_simplex_prod`.
* **Corner chops.** Chopping a vertex `v` off `Δ` at a small depth `ε`, the operation of the toric
  blowup at the fixed point over `v`, adds the exceptional generator `E = D none`, and the blowdown
  pullback `π : D j ↦ D (some j) + [j ∈ s] E` (`TauCeti.Toric.cornerChopPullback`) is a map of
  facet rings. The exceptional divisor meets the pullback of every divisor trivially:
  `E π(D j) = 0`, by the nonfaces `{E, D (some l)}` for `l ∉ s` and, for `j ∈ s`, the linear
  relation of the coordinate on `u j` at `v`
  (`TauCeti.Toric.IsSmoothVertex.eventually_mk_X_none_mul_cornerChopPullback_X_eq_zero`). The
  pullback of the point class is the point class
  (`TauCeti.Toric.IsDelzant.eventually_mk_cornerChopPullback_eq_pointClass`), read at the far end
  of an edge from `v`, and the self-intersection of the exceptional divisor is
  `Eⁿ = (-1)ⁿ⁻¹ pt` (`TauCeti.Toric.IsDelzant.eventually_mk_X_none_pow_cornerChop`), read at a
  new vertex, since `E D (some j) = -E²` for `j ∈ s`. As the class of the chop is `π h - ε E`
  (`TauCeti.Toric.supportClass_cornerChop`), these give `(π h - ε E) ^ n = π (hⁿ) + (-ε)ⁿ Eⁿ`, the
  facet-ring side of the volume `εⁿ / n!` removed by the chop.

## Main results

* `TauCeti.Toric.mk_neg_supportClass_pow_simplex`: the volume identity for the simplex.
* `TauCeti.Toric.mk_neg_supportClass_pow_simplex_prod`: the volume identity for a product of two
  simplices, the polytope of `ℂPᵐ × ℂPⁿ`.
* `TauCeti.Toric.IsDelzant.eventually_mk_X_none_pow_cornerChop`: the self-intersection
  `Eⁿ = (-1)ⁿ⁻¹ pt` of the exceptional divisor of a small corner chop.
* `TauCeti.Toric.IsDelzant.eventually_mk_cornerChopPullback_eq_pointClass`: the blowdown pullback
  of the point class is the point class.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 2.4 (blowups), 5.2 (the cohomology ring) and 5.3 (the volume
  of a polytope as an intersection number).
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
-/

public section

noncomputable section

open Filter Module Set Topology MvPolynomial
open scoped ENNReal Nat

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

variable [Fintype ι]

/-! ### The simplex -/

section Simplex

variable {a : ℝ}

/-- **The volume identity for the simplex.** For the standard simplex of size `a > 0` in `ℝⁿ`, the
polytope of `ℂPⁿ`, the class `-∑ j, c j D j` satisfies `(-∑ j, c j D j) ^ n = n! vol(Δ) pt`, where
`vol(Δ) = aⁿ / n!` (`TauCeti.Toric.dualMeasure_facetPolyhedron_simplex`). This is the case of the
simplex of `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow`. -/
theorem mk_neg_supportClass_pow_simplex (n : ℕ) [NeZero n] (ha : 0 < a) :
    Ideal.Quotient.mk (facetIdeal ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
        (simplexSupport a) ℝ) (-supportClass (simplexSupport a)) ^ finrank ℝ (Fin n → ℝ) =
      ((finrank ℝ (Fin n → ℝ))! * ((isIntegralLattice_intCast n).dualMeasure
        (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
          (simplexSupport a))).toReal) •
        (isDelzant_simplex (κ := Fin n) ha).pointClass ℝ (isIntegralLattice_intCast n) :=
  (isDelzant_simplex ha).mk_neg_supportClass_pow (isIntegralLattice_intCast n)

end Simplex

/-! ### Products -/

section Prod

/-- **The volume identity for `ℂPᵐ × ℂPⁿ`.** For the product of the standard simplices of sizes
`a, b > 0` in `ℝᵐ` and `ℝⁿ`, `(-∑ j, c j D j) ^ (m + n) = (m + n)! vol(Δ) pt`. For `m = n = 1` this
is the rectangle `[0, a] × [0, b]` of `S² × S²`, of area `a b`. -/
theorem mk_neg_supportClass_pow_simplex_prod (m n : ℕ) [NeZero m] [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Ideal.Quotient.mk (facetIdeal (((Int.castAddHom ℝ).compLeft (Fin m)).prodMap
        ((Int.castAddHom ℝ).compLeft (Fin n))) (prodNormal (simplexNormal (Fin m))
        (simplexNormal (Fin n))) (Sum.elim (simplexSupport a) (simplexSupport b)) ℝ)
        (-supportClass (Sum.elim (simplexSupport a) (simplexSupport b))) ^
          finrank ℝ ((Fin m → ℝ) × (Fin n → ℝ)) =
      ((finrank ℝ ((Fin m → ℝ) × (Fin n → ℝ)))! *
        (((isIntegralLattice_intCast m).prod (isIntegralLattice_intCast n)).dualMeasure
          (facetPolyhedron (((Int.castAddHom ℝ).compLeft (Fin m)).prodMap
            ((Int.castAddHom ℝ).compLeft (Fin n))) (prodNormal (simplexNormal (Fin m))
            (simplexNormal (Fin n))) (Sum.elim (simplexSupport a) (simplexSupport b)))).toReal) •
        ((isDelzant_simplex ha).prod (isIntegralLattice_intCast m).injective
          (isIntegralLattice_intCast n).injective (isDelzant_simplex hb)).pointClass ℝ
          ((isIntegralLattice_intCast m).prod (isIntegralLattice_intCast n)) :=
  ((isDelzant_simplex ha).prod (isIntegralLattice_intCast m).injective
    (isIntegralLattice_intCast n).injective (isDelzant_simplex hb)).mk_neg_supportClass_pow
      ((isIntegralLattice_intCast m).prod (isIntegralLattice_intCast n))

end Prod

/-! ### Corner chops -/

section CornerChop

variable [DecidableEq ι] {s : Finset ι} {ε : ℝ} (k : Type*) [CommRing k]

omit [Fintype ι] [DecidableEq ι] in
/-- At a smooth vertex in an integral lattice, the facets `s` meeting there number `finrank ℝ V`. -/
private theorem IsSmoothVertex.card_eq_finrank_real (hi : IsIntegralLattice i)
    {v : StrongDual ℝ V} (hv : IsSmoothVertex i u c v)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) : s.card = finrank ℝ V :=
  (hv.card_eq_finrank hs).trans hi.finrank_eq

/-- With `E π(D j) = 0` for every `j`, the exceptional divisor satisfies
`E ∏_{j ∈ T} D (some j) = (-1) ^ |T| E ^ (|T| + 1)` for every set `T` of corner facets. -/
private theorem mk_X_none_mul_prod_X_some
    (hE : ∀ j, Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
      (X none) * Ideal.Quotient.mk _ (cornerChopPullback s k (X j)) = 0)
    {T : Finset ι} (hT : T ⊆ s) :
    Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k) (X none) *
        ∏ j ∈ T, Ideal.Quotient.mk _ (X (some j)) =
      (-1) ^ T.card * Ideal.Quotient.mk _ (X none) ^ (T.card + 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have hjs := hT (Finset.mem_insert_self j T)
    have hEj := hE j
    simp only [cornerChopPullback_X, hjs, ↓reduceIte, map_add] at hEj
    have ih' := ih ((Finset.subset_insert j T).trans hT)
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    linear_combination Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s)
        (cornerChopSupport c s ε) k) (X (some j)) * ih' +
      (-1) ^ T.card * Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s)
        (cornerChopSupport c s ε) k) (X none) ^ T.card * hEj

variable (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i) {v : StrongDual ℝ V}
  (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
  (hs : (s : Set ι) = activeSet (facetPairing i u) c v)

include hΔ hi hv hs

omit [DecidableEq ι] in
/-- **The self-intersection of the exceptional divisor.** Let `v` be a vertex of a Delzant polytope
`Δ` of dimension `n ≥ 1`, at which the facets `s` meet. For every sufficiently small `ε > 0`, if
the polyhedron chopped at depth `ε` is Delzant, the exceptional generator `E = D none` of its facet
ring satisfies `Eⁿ = (-1)ⁿ⁻¹ pt`, as the exceptional divisor `ℂPⁿ⁻¹` of the blowup of a point has
normal bundle `O(-1)`. -/
theorem IsDelzant.eventually_mk_X_none_pow_cornerChop (hV : 0 < finrank ℝ V) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε),
      Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
          (X none) ^ finrank ℝ V =
        ((-1 : k) ^ (finrank ℝ V - 1)) • hΔ'.pointClass k hi := by
  classical
  have hsv := hΔ.isSmoothVertex v hv
  have hvP := extremePoints_subset hv
  filter_upwards [self_mem_nhdsWithin, (hsv.eventually_forall_lt_apply hi hvP hs).filter_mono
    nhdsWithin_le_nhds,
    hsv.eventually_mk_X_none_mul_cornerChopPullback_X_eq_zero (k := k) hi hvP hs]
    with ε (hε0 : 0 < ε) hε hE hΔ'
  have hcard := hsv.card_eq_finrank_real hi hs
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (hcard ▸ hV)
  obtain ⟨x, hx, hxA⟩ := hsv.exists_mem_extremePoints_cornerChop_activeSet_eq hi hs hε0 hε hj₀
  -- The monomial of the new vertex is `E ∏_{j ∈ s, j ≠ j₀} D (some j) = (-1)ⁿ⁻¹ Eⁿ`.
  rw [← hΔ'.mk_activeMonomial_eq_pointClass hi ⟨x, hx⟩, activeMonomial_eq_prod hxA.symm,
    Finset.prod_insertNone, map_mul, map_prod, mk_X_none_mul_prod_X_some k hE
      (Finset.erase_subset _ _), Finset.card_erase_of_mem hj₀, hcard, Nat.sub_add_cancel hV]
  simp [← smul_mul_assoc, ← smul_pow]

/-- **The blowdown pullback of the point class is the point class.** Let `v` be a vertex of a
Delzant polytope `Δ` of dimension `n ≥ 1`, at which the facets `s` meet. For every sufficiently
small `ε > 0`, if the polyhedron chopped at depth `ε` is Delzant, the blowdown pullback
`D j ↦ D (some j) + [j ∈ s] E` sends every representative of the point class of `Δ` to a
representative of the point class of the chop. It is read at the far end of an edge from `v`,
whose monomial pulls back to its own monomial, since `E` meets no facet off the corner. -/
theorem IsDelzant.eventually_mk_cornerChopPullback_eq_pointClass (hV : 0 < finrank ℝ V) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε),
      ∀ p : MvPolynomial ι k, Ideal.Quotient.mk (facetIdeal i u c k) p = hΔ.pointClass k hi →
        Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
          (cornerChopPullback s k p) = hΔ'.pointClass k hi := by
  have hsv := hΔ.isSmoothVertex v hv
  have hvP := extremePoints_subset hv
  filter_upwards [self_mem_nhdsWithin, (hsv.eventually_forall_lt_apply hi hvP hs).filter_mono
    nhdsWithin_le_nhds,
    hsv.eventually_mk_X_none_mul_cornerChopPullback_X_eq_zero (k := k) hi hvP hs,
    hsv.eventually_facetIdeal_le_comap_cornerChopPullback (k := k) hi hvP hs]
    with ε (hε0 : 0 < ε) hε hE hle hΔ' p hp
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (hsv.card_eq_finrank_real hi hs ▸ hV)
  obtain ⟨y, hy', j', hj's, hy, hyA, hyA'⟩ :=
    hΔ.exists_edgeEnd_mem_extremePoints_cornerChop hi hv hs hε0 hε hj₀
  -- Replace `p` by the monomial of `y`, which represents the same class.
  have hpy : Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
      (cornerChopPullback s k p) = Ideal.Quotient.mk _
        (cornerChopPullback s k (∏ l ∈ insert j' (s.erase j₀), X l)) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    refine hle (Ideal.Quotient.eq.1 ?_)
    rw [hp, ← activeMonomial_eq_prod hyA.symm, hΔ.mk_activeMonomial_eq_pointClass hi ⟨y, hy⟩]
  have hj'E : Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
      (X (some j')) * Ideal.Quotient.mk _ (X none) = 0 := by
    rw [mul_comm]
    simpa only [cornerChopPullback_X, hj's, ↓reduceIte, add_zero] using hE j'
  have hj' : j' ∉ s.erase j₀ := fun h ↦ hj's (Finset.mem_of_mem_erase h)
  -- The corner facets other than `j₀` pull back to `D (some l) + E`, and `j'` to `D (some j')`.
  have hprod : ∏ l ∈ s.erase j₀, Ideal.Quotient.mk
      (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
        (cornerChopPullback s k (X l)) =
      ∏ l ∈ s.erase j₀, (Ideal.Quotient.mk _ (X (some l)) + Ideal.Quotient.mk _ (X none)) :=
    Finset.prod_congr rfl fun l hl ↦ by
      simp only [cornerChopPullback_X, Finset.mem_of_mem_erase hl, ↓reduceIte, map_add]
  rw [hpy, ← hΔ'.mk_activeMonomial_eq_pointClass hi ⟨y, hy'⟩, activeMonomial_eq_prod hyA'.symm,
    map_prod, map_prod, Finset.prod_insert hj', Finset.prod_map, Finset.prod_insert hj', hprod]
  simp only [cornerChopPullback_X, hj's, ↓reduceIte, add_zero, map_mul, map_prod,
    Function.Embedding.some_apply]
  -- Since `D (some j') E = 0`, the factors `D (some l) + E` multiply `D (some j')` as `D (some l)`.
  exact Finset.mul_prod_add_eq_of_mul_eq_zero _ hj'E _

end CornerChop

end TauCeti.Toric
