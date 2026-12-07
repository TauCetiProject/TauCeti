/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.CornerChop
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Prod
public import TauCeti.Geometry.Toric.Delzant.FacetRing.TopDegree
public import TauCeti.Geometry.Toric.Delzant.Volume

import Mathlib.Algebra.BigOperators.Option
import TauCeti.Algebra.Ring.Commute

/-!
# The volume identity in the facet ring of a Delzant polytope

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a Delzant polytope of dimension `n` in an integral
lattice, and let `FacetRing i u c ℝ = ℝ[D j | j ∈ ι] ⧸ (I_SR + J)` be its facet presentation ring
(`TauCeti.Toric.FacetRing`), the presentation of the cohomology ring of the symplectic toric
manifold `M_Δ`. The class `-2π ∑ j, c j D j` corresponds to the class `[ω]` of the reduced
symplectic form, and the degree-`n` part of the facet ring is spanned by the point class `pt`
(`TauCeti.Toric.IsDelzant.pointClass`). Since `M_Δ` has symplectic volume `(2π)ⁿ vol(Δ)`
(`TauCeti.Toric.IsDelzant.liouvilleMeasure_univ_delzantQuotientSymplecticForm`), the expected
identity `∫ ωⁿ / n! = vol(M_Δ)` reads, in the facet ring,

`(-∑ j, c j D j) ^ n = n! vol(Δ) pt`,

with `vol` the lattice-normalized measure (`TauCeti.Toric.IsIntegralLattice.dualMeasure`). This file
proves it for the standard simplices and shows that it passes to products and to small corner
chops. So it holds for every polytope obtained from simplices by products and small corner chops,
for instance the rectangles of `S² × S²` and the polytopes of the blowups of `ℂPⁿ` at fixed points
with small weights.
The general case is not proved here.

* **Simplices.** For the simplex of size `a > 0` in `ℝⁿ`, every generator is the hyperplane class
  `x = D none`, the class `-∑ j, c j D j` is `a x` and the point class is `xⁿ`, while the volume is
  `aⁿ / n!` (`TauCeti.Toric.mk_neg_supportClass_pow_simplex`).
* **Products.** The facet ring of `Δ × Δ'` receives the facet rings of the factors by
  `D j ↦ D (inl j)` and `D j' ↦ D (inr j')`. The class of the product is the sum of the images
  `h` and `h'` of the classes of the factors, and the point class of the product is the product of
  the images of their point classes (`TauCeti.Toric.IsDelzant.pointClass_prod`). In
  `(h + h') ^ (n + n')`, only the term `binom(n + n', n) hⁿ h'ⁿ'` survives, since the powers of
  `h` and `h'` beyond the dimensions vanish
  (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_eq_zero`). The identity follows from
  `binom(n + n', n) n! n'! = (n + n')!` and `vol(Δ × Δ') = vol(Δ) vol(Δ')`
  (`TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_prod`).
* **Corner chops.** Chopping a vertex `v` off `Δ` at a small depth `ε`, the operation of the toric
  blowup at the fixed point over `v`, adds the exceptional generator `E = D none`, and the blowdown
  pullback `π : D j ↦ D (some j) + [j ∈ s] E` (`TauCeti.Toric.cornerChopPullback`) is a map of
  facet rings. The class `-∑ j, c j D j` of the chop is `π h - ε E`
  (`TauCeti.Toric.supportClass_cornerChop`). The exceptional divisor meets the pullback of every
  divisor trivially: `E π(D j) = 0`, by the nonfaces `{E, D (some l)}` for `l ∉ s` and, for
  `j ∈ s`, the linear relation of the coordinate on `u j` at `v`
  (`TauCeti.Toric.IsSmoothVertex.eventually_mk_X_none_mul_cornerChopPullback_X_eq_zero`). Hence
  `(π h - ε E) ^ n = π (hⁿ) + (-ε)ⁿ Eⁿ`. The pullback of the point class is the point class
  (`TauCeti.Toric.IsDelzant.eventually_mk_cornerChopPullback_eq_pointClass`), read at the far end
  of an edge from `v`, and the self-intersection of the exceptional divisor is
  `Eⁿ = (-1)ⁿ⁻¹ pt` (`TauCeti.Toric.IsDelzant.eventually_mk_X_none_pow_cornerChop`), read at a
  new vertex, since `E D (some j) = -E²` for `j ∈ s`. So the chop has
  `(n! vol(Δ) - εⁿ) pt`, and chopping removes `εⁿ / n!` from the volume
  (`TauCeti.Toric.IsDelzant.eventually_mk_neg_supportClass_pow_cornerChop`).

## Main results

* `TauCeti.Toric.mk_neg_supportClass_pow_simplex`: the volume identity for the simplex.
* `TauCeti.Toric.IsDelzant.mk_neg_supportClass_pow_prod`: the volume identity for a product.
* `TauCeti.Toric.IsDelzant.eventually_mk_neg_supportClass_pow_cornerChop`: the volume identity for
  a small corner chop.
* `TauCeti.Toric.mk_neg_supportClass_pow_simplex_prod`: the volume identity for a product of two
  simplices, the polytope of `ℂPᵐ × ℂPⁿ`.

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
polytope of `ℂPⁿ`, the class `-∑ j, c j D j` satisfies
`(-∑ j, c j D j) ^ n = n! vol(Δ) pt`: it is `a x` for the hyperplane class `x`, the point class is
`xⁿ`, and the volume is `aⁿ / n!`. -/
theorem mk_neg_supportClass_pow_simplex (n : ℕ) [NeZero n] (ha : 0 < a) :
    Ideal.Quotient.mk (facetIdeal ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
        (simplexSupport a) ℝ) (-supportClass (simplexSupport a)) ^ finrank ℝ (Fin n → ℝ) =
      ((finrank ℝ (Fin n → ℝ))! * ((isIntegralLattice_intCast n).dualMeasure
        (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
          (simplexSupport a))).toReal) •
        (isDelzant_simplex (κ := Fin n) ha).pointClass ℝ (isIntegralLattice_intCast n) := by
  set I := facetIdeal ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
    (simplexSupport a) ℝ
  have hΔ := isDelzant_simplex (κ := Fin n) ha
  -- The point class is the monomial of the corner `0`, the product of the coordinate generators,
  -- each of which is the generator `x = D none`.
  have h0 : (0 : StrongDual ℝ (Fin n → ℝ)) ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n))
      (simplexNormal (Fin n)) (simplexSupport a)).extremePoints ℝ :=
    (mem_extremePoints_facetPolyhedron_simplex_iff ha).2 (Or.inl rfl)
  have hpt : hΔ.pointClass ℝ (isIntegralLattice_intCast n) =
      Ideal.Quotient.mk I (X none) ^ n := by
    rw [← hΔ.mk_activeMonomial_eq_pointClass (isIntegralLattice_intCast n) ⟨0, h0⟩,
      activeMonomial_eq_prod (coe_map_some_eq_activeSet_simplex_zero ha.ne'), map_prod,
      Finset.prod_map]
    simp [I, mk_X_simplex]
  -- The class `-∑ j, c j D j` is `a x`, and `n! vol(Δ) = aⁿ`.
  have hx : Ideal.Quotient.mk I (-supportClass (simplexSupport a)) =
      a • Ideal.Quotient.mk I (X none) := by
    rw [supportClass_simplex, neg_neg, C_mul', ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul]
  have hvol : (n ! : ℝ) * ((isIntegralLattice_intCast n).dualMeasure
      (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin n)) (simplexNormal (Fin n))
        (simplexSupport a))).toReal = a ^ n := by
    rw [dualMeasure_facetPolyhedron_simplex n ha.le, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  rw [finrank_fin_fun, hvol, hx, hpt, smul_pow]

end Simplex

/-! ### Products -/

section Prod

variable {ι' N' V' : Type*} [Fintype ι'] [AddCommGroup N'] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {i' : N' →+ V'} {u' : ι' → N'} {c' : ι' → ℝ}

variable (hΔ : IsDelzant i u c) (hΔ' : IsDelzant i' u' c') (hi : IsIntegralLattice i)
  (hi' : IsIntegralLattice i')
include hΔ hΔ' hi hi'

/-- **The volume identity for a product.** If the identity `(-∑ j, c j D j) ^ n = n! vol(Δ) pt`
holds for two Delzant polytopes `Δ` and `Δ'`, it holds for their product `Δ × Δ'`, the polytope of
the product of their symplectic toric manifolds. -/
theorem IsDelzant.mk_neg_supportClass_pow_prod
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]
    [MeasurableSpace (StrongDual ℝ V')] [BorelSpace (StrongDual ℝ V')]
    [MeasurableSpace (StrongDual ℝ (V × V'))] [BorelSpace (StrongDual ℝ (V × V'))]
    (h : Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ finrank ℝ V =
      ((finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) • hΔ.pointClass ℝ hi)
    (h' : Ideal.Quotient.mk (facetIdeal i' u' c' ℝ) (-supportClass c') ^ finrank ℝ V' =
      ((finrank ℝ V')! * (hi'.dualMeasure (facetPolyhedron i' u' c')).toReal) •
        hΔ'.pointClass ℝ hi') :
    Ideal.Quotient.mk (facetIdeal (i.prodMap i') (prodNormal u u') (Sum.elim c c') ℝ)
        (-supportClass (Sum.elim c c')) ^ finrank ℝ (V × V') =
      ((finrank ℝ (V × V'))! * ((hi.prod hi').dualMeasure
        (facetPolyhedron (i.prodMap i') (prodNormal u u') (Sum.elim c c'))).toReal) •
        (hΔ.prod hi.injective hi'.injective hΔ').pointClass ℝ (hi.prod hi') := by
  have := hi.finiteDimensional
  have := hi'.finiteDimensional
  set f := Ideal.quotientMapₐ (facetIdeal (i.prodMap i') (prodNormal u u') (Sum.elim c c') ℝ)
    (rename Sum.inl) (facetIdeal_le_comap_rename_inl ℝ)
  set f' := Ideal.quotientMapₐ (facetIdeal (i.prodMap i') (prodNormal u u') (Sum.elim c c') ℝ)
    (rename Sum.inr) (facetIdeal_le_comap_rename_inr ℝ)
  set x := Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c)
  set x' := Ideal.Quotient.mk (facetIdeal i' u' c' ℝ) (-supportClass c')
  set n := finrank ℝ V
  set n' := finrank ℝ V'
  -- The class of the product is `f x + f' x'`.
  have hsum : Ideal.Quotient.mk (facetIdeal (i.prodMap i') (prodNormal u u') (Sum.elim c c') ℝ)
      (-supportClass (Sum.elim c c')) = f x + f' x' := by
    rw [supportClass_prod, neg_add, map_add, ← map_neg, ← map_neg, Ideal.quotient_map_mkₐ,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  -- In the binomial expansion of `(f x + f' x') ^ (n + n')`, only the term of `xⁿ x'ⁿ'` survives.
  have hexp : (f x + f' x') ^ (n + n') = ((n + n').choose n : ℝ) • (f (x ^ n) * f' (x' ^ n')) := by
    rw [add_pow, Finset.sum_eq_single n]
    · rw [Nat.add_sub_cancel_left, map_pow, map_pow, mul_comm, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℝ]
    · intro m _ hmn
      rcases lt_or_gt_of_ne hmn with hm | hm
      · rw [← map_pow f', hΔ'.mk_neg_supportClass_pow_eq_zero hi' (by rw [hi'.finrank_eq]; omega),
          map_zero, mul_zero, zero_mul]
      · rw [← map_pow f, hΔ.mk_neg_supportClass_pow_eq_zero hi (hi.finrank_eq ▸ hm), map_zero,
          zero_mul, zero_mul]
    · intro hn
      simp at hn
  -- The scalars: `binom(n + n', n) n! vol(Δ) n'! vol(Δ') = (n + n')! vol(Δ × Δ')`.
  have hvol : ((n + n').choose n : ℝ) * ((n ! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) *
      (n' ! * (hi'.dualMeasure (facetPolyhedron i' u' c')).toReal)) =
      (n + n')! * ((hi.prod hi').dualMeasure
        (facetPolyhedron (i.prodMap i') (prodNormal u u') (Sum.elim c c'))).toReal := by
    rw [hi.dualMeasure_facetPolyhedron_prod hi', ENNReal.toReal_mul,
      ← Nat.add_choose_mul_factorial_mul_factorial n n', Nat.choose_symm_add]
    push_cast
    ring
  rw [hsum, finrank_prod, hexp, h, h', map_smul, map_smul, smul_mul_smul_comm,
    ← hΔ.pointClass_prod ℝ hΔ' hi hi', smul_smul, hvol]

omit hΔ hΔ' hi hi' in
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
  (isDelzant_simplex ha).mk_neg_supportClass_pow_prod (isDelzant_simplex hb)
    (isIntegralLattice_intCast m) (isIntegralLattice_intCast n)
    (mk_neg_supportClass_pow_simplex m ha) (mk_neg_supportClass_pow_simplex n hb)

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

omit [Fintype ι] [DecidableEq ι] in
/-- If `a e = 0`, the factors `g l + e` multiply `a` as the factors `g l` do. -/
private theorem mul_prod_add_eq_of_mul_eq_zero {R : Type*} [CommRing R] {a e : R} (g : ι → R)
    (h : a * e = 0) (T : Finset ι) : a * ∏ l ∈ T, (g l + e) = a * ∏ l ∈ T, g l := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert l T hl ih =>
    rw [Finset.prod_insert hl, Finset.prod_insert hl]
    linear_combination (g l + e) * ih + (∏ l ∈ T, g l) * h

omit [Fintype ι] [DecidableEq ι] in
/-- The sign of the self-intersection term: `(-ε)ⁿ (-1)ⁿ⁻¹ = -εⁿ` for `n ≠ 0`. -/
private theorem neg_pow_mul_neg_one_pow_sub_one {R : Type*} [CommRing R] (a : R) {n : ℕ}
    (hn : n ≠ 0) : (-a) ^ n * (-1) ^ (n - 1) = -a ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [Nat.add_sub_cancel]
  ring_nf
  simp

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
  rw [← smul_mul_assoc, ← smul_pow, neg_one_smul, neg_neg, one_pow, one_mul]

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
  exact mul_prod_add_eq_of_mul_eq_zero _ hj'E _

omit [DecidableEq ι] in
/-- **The volume identity for a small corner chop.** Let `v` be a vertex of a Delzant polytope `Δ`
of dimension `n ≥ 1`, at which the facets `s` meet, and suppose that
`(-∑ j, c j D j) ^ n = n! vol(Δ) pt` in the facet ring of `Δ`. Then for every sufficiently small
`ε > 0`, if the polyhedron chopped at depth `ε` is Delzant (as it is for small `ε` in dimension at
least two, `TauCeti.Toric.IsDelzant.eventually_isDelzant_cornerChop`), the same identity holds for
it. This is the toric symplectic blowup at the fixed point over `v`, of weight `ε`: in the facet
ring, `(π h - ε E) ^ n = π(hⁿ) + (-ε)ⁿ Eⁿ = (n! vol(Δ) - εⁿ) pt`, and the chop removes `εⁿ / n!`
from the volume. -/
theorem IsDelzant.eventually_mk_neg_supportClass_pow_cornerChop
    [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)] (hV : 0 < finrank ℝ V)
    (h : Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c) ^ finrank ℝ V =
      ((finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i u c)).toReal) • hΔ.pointClass ℝ hi) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ hΔ' : IsDelzant i (cornerChopNormal u s) (cornerChopSupport c s ε),
      Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
          (-supportClass (cornerChopSupport c s ε)) ^ finrank ℝ V =
        ((finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i (cornerChopNormal u s)
          (cornerChopSupport c s ε))).toReal) • hΔ'.pointClass ℝ hi := by
  classical
  have hsv := hΔ.isSmoothVertex v hv
  have hvP := extremePoints_subset hv
  filter_upwards [self_mem_nhdsWithin,
    hsv.eventually_mk_X_none_mul_cornerChopPullback_X_eq_zero (k := ℝ) hi hvP hs,
    hΔ.eventually_mk_X_none_pow_cornerChop ℝ hi hv hs hV,
    hΔ.eventually_mk_cornerChopPullback_eq_pointClass ℝ hi hv hs hV,
    hsv.eventually_facetIdeal_le_comap_cornerChopPullback (k := ℝ) hi hvP hs,
    hi.eventually_dualMeasure_facetPolyhedron_cornerChop_add hsv hvP hs]
    with ε (hε0 : 0 < ε) hE hEpow hpt hle hvol hΔ'
  set f := Ideal.quotientMapₐ (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
    (cornerChopPullback s ℝ) hle
  set E := Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
    (X none)
  set x := Ideal.Quotient.mk (facetIdeal i u c ℝ) (-supportClass c)
  -- The class of the chop is `f x - ε E`, and `f x E = 0`.
  have hsc : Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
      (-supportClass (cornerChopSupport c s ε)) = f x + (-ε) • E := by
    rw [supportClass_cornerChop, C_mul', neg_add, ← map_neg, ← neg_smul,
      ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_add, map_smul, Ideal.quotient_map_mkₐ,
      Ideal.Quotient.mkₐ_eq_mk]
  have hxE : f x * E = 0 := by
    have hfx : f x = Ideal.Quotient.mk
        (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
        (cornerChopPullback s ℝ (-supportClass c)) := by
      rw [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
    have hneg : -supportClass c = ∑ j, C (-c j) * X j := by
      simp [supportClass_def, ← Finset.sum_neg_distrib]
    rw [hfx, hneg, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.algHom_C, mul_assoc, mul_comm _ E, hE j, mul_zero]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (hΔ.pointClass ℝ hi)
  have hfpt : f (hΔ.pointClass ℝ hi) = hΔ'.pointClass ℝ hi := by
    rw [← hq]
    exact hpt hΔ' q hq
  -- The scalars: `n! vol(Δ) - εⁿ = n! vol(chop)`.
  have hvol' : (finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i u c)).toReal -
      ε ^ finrank ℝ V = (finrank ℝ V)! * (hi.dualMeasure (facetPolyhedron i (cornerChopNormal u s)
        (cornerChopSupport c s ε))).toReal := by
    rw [← hvol, ENNReal.toReal_add (hΔ'.dualMeasure_facetPolyhedron_lt_top hi).ne
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    field_simp
    ring
  rw [hsc, (Commute.all _ _).add_pow_eq_pow_add_pow_of_mul_eq_zero
      (by rw [mul_smul_comm, hxE, smul_zero]) hV.ne', ← map_pow, h,
    map_smul, hfpt, smul_pow, hEpow hΔ', smul_smul, ← add_smul,
    neg_pow_mul_neg_one_pow_sub_one ε hV.ne', ← sub_eq_add_neg, hvol']

end CornerChop

end TauCeti.Toric
