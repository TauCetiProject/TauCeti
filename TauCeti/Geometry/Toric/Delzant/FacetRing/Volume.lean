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
  (`TauCeti.Toric.IsSmoothVertex.eventually_mk_X_none_mul_cornerChopPullback`). Hence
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
  rw [finrank_fin_fun, dualMeasure_facetPolyhedron_simplex n ha.le, hpt, supportClass_simplex,
    neg_neg, ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ (by positivity), C_mul',
    ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul, smul_pow]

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
    rw [supportClass_prod, neg_add, map_add, ← map_neg, ← map_neg]
    rfl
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
  rw [hsum, finrank_prod, hexp, h, h', map_smul, map_smul, smul_mul_smul_comm,
    ← hΔ.pointClass_prod ℝ hΔ' hi hi', smul_smul,
    hi.dualMeasure_facetPolyhedron_prod hi', ENNReal.toReal_mul,
    ← Nat.add_choose_mul_factorial_mul_factorial n n', Nat.choose_symm_add]
  congr 1
  push_cast
  ring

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

omit [DecidableEq ι] in
/-- On a set of facets containing the new facet and one old facet `l` outside the corner facets
`s`, the product `E D (some l)` vanishes in the facet ring of the chop. -/
private theorem mk_X_none_mul_X_some_eq_zero {l : ι}
    (hl : IsNonface i (cornerChopNormal u s) (cornerChopSupport c s ε)
      ({l} : Finset ι).insertNone) :
    Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k) (X none) *
      Ideal.Quotient.mk _ (X (some l)) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  refine stanleyReisnerIdeal_le_facetIdeal _ _ _ k ?_
  simpa [Finset.prod_insertNone] using hl.prod_mem_stanleyReisnerIdeal (k := k)

/-- **The exceptional divisor meets the pullback of every divisor trivially**, at a fixed depth
for which `E D (some l) = 0` for the facets `l` off the corner: `E π(D j) = 0` for every `j`. For
`j ∈ s`, multiplying the linear relation of the coordinate on `u j` at the corner by `E` leaves
`E² + E D (some j) = E π(D j)`. -/
private theorem mk_X_none_mul_cornerChopPullback_X {v : StrongDual ℝ V}
    (hv : IsSmoothVertex i u c v) (hs : (s : Set ι) = activeSet (facetPairing i u) c v)
    (hE : ∀ l ∉ s, IsNonface i (cornerChopNormal u s) (cornerChopSupport c s ε)
      ({l} : Finset ι).insertNone) (j : ι) :
    Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k) (X none) *
      Ideal.Quotient.mk _ (cornerChopPullback s k (X j)) = 0 := by
  by_cases hj : j ∉ s
  · simp only [cornerChopPullback_X, hj, ↓reduceIte, add_zero]
    exact mk_X_none_mul_X_some_eq_zero k (hE j hj)
  rw [not_not] at hj
  -- The coordinate `ψ` on `u j` in the basis of normals at the corner.
  set ψ : N →+ k := (Int.castAddHom k).comp
    (hv.basis.coord ⟨j, hs ▸ Finset.mem_coe.2 hj⟩).toAddMonoidHom
  have hψ (l : ι) (hl : l ∈ s) : ψ (u l) = if l = j then 1 else 0 := by
    have : ψ (u l) = (hv.basis.repr (hv.basis ⟨l, hs ▸ Finset.mem_coe.2 hl⟩)
        ⟨j, hs ▸ Finset.mem_coe.2 hj⟩ : k) := by
      simp [ψ, Module.Basis.coord_apply]
    rw [this, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  have hrel := sum_smul_mkₐ_X_mul_eq_zero i (cornerChopNormal u s) (cornerChopSupport c s ε) ψ
    (X none)
  rw [Fintype.sum_option, Finset.sum_eq_single j (fun l _ hlj ↦ ?_) (by simp)] at hrel
  · simp only [cornerChopNormal_none, cornerChopNormal_some, map_sum,
      Finset.sum_congr rfl hψ, Finset.sum_ite_eq', hj, hψ j hj, ↓reduceIte, one_smul,
      Ideal.Quotient.mkₐ_eq_mk, map_mul] at hrel
    simp only [cornerChopPullback_X, hj, ↓reduceIte, map_add]
    linear_combination hrel
  · by_cases hl : l ∈ s
    · rw [cornerChopNormal_some, hψ l hl, ite_eq_right_iff.2 fun h ↦ (hlj h).elim, zero_smul]
    · rw [Ideal.Quotient.mkₐ_eq_mk, map_mul, mul_comm, mk_X_none_mul_X_some_eq_zero k (hE l hl),
        smul_zero]

omit [DecidableEq ι] in
/-- With `E π(D j) = 0` for `j ∈ s`, the exceptional divisor satisfies
`E ∏_{j ∈ T} D (some j) = (-1) ^ |T| E ^ (|T| + 1)` for every set `T` of corner facets. -/
private theorem mk_X_none_mul_prod_X_some {v : StrongDual ℝ V}
    (hv : IsSmoothVertex i u c v) (hs : (s : Set ι) = activeSet (facetPairing i u) c v)
    (hE : ∀ l ∉ s, IsNonface i (cornerChopNormal u s) (cornerChopSupport c s ε)
      ({l} : Finset ι).insertNone) {T : Finset ι} (hT : T ⊆ s) :
    Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k) (X none) *
        ∏ j ∈ T, Ideal.Quotient.mk _ (X (some j)) =
      (-1) ^ T.card * Ideal.Quotient.mk _ (X none) ^ (T.card + 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have hjs := hT (Finset.mem_insert_self j T)
    have hEj := mk_X_none_mul_cornerChopPullback_X k hv hs hE j
    simp only [cornerChopPullback_X, hjs, ↓reduceIte, map_add] at hEj
    have ih' := ih ((Finset.subset_insert j T).trans hT)
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    linear_combination Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s)
        (cornerChopSupport c s ε) k) (X (some j)) * ih' +
      (-1) ^ T.card * Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s)
        (cornerChopSupport c s ε) k) (X none) ^ T.card * hEj

omit [Fintype ι] in
/-- **A new vertex of the chop.** At a depth `ε > 0` for which the facets off the corner stay
inactive on the simplex of depth `ε` at the corner `v`, the point at depth `ε` on the edge from `v`
along which `j₀ ∈ s` becomes inactive is a vertex of the chop, lying on the new facet and on the
corner facets other than `j₀`. -/
private theorem exists_mem_extremePoints_cornerChop_activeSet_eq [Finite ι]
    (hi : IsIntegralLattice i)
    {v : StrongDual ℝ V} (hv : IsSmoothVertex i u c v)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k))) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    ∃ x ∈ (facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε)).extremePoints ℝ,
      activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) x =
        ↑(s.erase j₀).insertNone := by
  obtain ⟨w, hw, -⟩ := hv.exists_coord hi hs
  have hvs := apply_eq_of_coe_eq_activeSet hs
  set x := v + ε • w j₀
  have hx (j : ι) (hj : j ∈ s) : x (i (u j)) = c j + if j = j₀ then ε else 0 := by
    simp [x, hvs j hj, hw j₀ hj₀ j hj, eq_comm]
  have hsum : ∑ j ∈ s, (x (i (u j)) - c j) = ε := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hx j hj, add_sub_cancel_left],
      Finset.sum_ite_eq', ite_eq_left_iff.2 fun h ↦ (h hj₀).elim]
  have hxs (j : ι) (hj : j ∈ s) : c j ≤ x (i (u j)) := by
    rw [hx j hj]
    split_ifs <;> linarith
  have hoff := hε x hxs hsum.le
  refine ⟨x, (hv.mem_extremePoints_facetPolyhedron_cornerChop_iff hi hs hε0 hε).2
    (Or.inr ⟨j₀, hj₀, by simp [hx j₀ hj₀], fun j hj hne ↦ by simp [hx j hj, hne]⟩), ?_⟩
  ext (_ | l)
  · simp [hsum]
  · rw [some_mem_activeSet_cornerChop_iff, mem_activeSet_facetPairing]
    by_cases hl : l ∈ s
    · by_cases hlj : l = j₀
      · subst hlj
        simp [hx l hl, hε0.ne']
      · simp [hx l hl, hlj, hl]
    · simp [hl, (hoff l hl).ne']

omit [Fintype ι] in
/-- **The far end of an edge from the corner is a vertex of the chop.** At a depth `ε > 0` for
which the facets off the corner stay inactive on the simplex of depth `ε` at the corner `v`, the far
end of the edge leaving `v` off the corner facet `j₀` is a vertex of the chop. The facets through it
are those through `v` with `j₀` exchanged for a facet `j'` off the corner, and the new facet does
not pass through it. -/
private theorem IsDelzant.exists_edgeEnd_mem_extremePoints_cornerChop [Finite ι]
    (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) {v : StrongDual ℝ V}
    (hv : v ∈ (facetPolyhedron i u c).extremePoints ℝ)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) (hε0 : 0 < ε)
    (hε : ∀ x : StrongDual ℝ V, (∀ j ∈ s, c j ≤ x (i (u j))) → ∑ j ∈ s, (x (i (u j)) - c j) ≤ ε →
      ∀ k ∉ s, c k < x (i (u k))) {j₀ : ι} (hj₀ : j₀ ∈ s) :
    ∃ y ∈ (facetPolyhedron i (cornerChopNormal u s) (cornerChopSupport c s ε)).extremePoints ℝ,
      ∃ j' ∉ s, y ∈ (facetPolyhedron i u c).extremePoints ℝ ∧
        activeSet (facetPairing i u) c y = ↑(insert j' (s.erase j₀)) ∧
        activeSet (facetPairing i (cornerChopNormal u s)) (cornerChopSupport c s ε) y =
          ↑((insert j' (s.erase j₀)).map .some) := by
  have hj₀v : j₀ ∈ activeSet (facetPairing i u) c v := hs ▸ Finset.mem_coe.2 hj₀
  set y := hΔ.edgeEnd hi ⟨v, hv⟩ ⟨j₀, hj₀v⟩
  obtain ⟨j', hj'v, hy⟩ := hΔ.exists_activeSet_edgeEnd_eq_insert hi (v := ⟨v, hv⟩) (j := ⟨j₀, hj₀v⟩)
  have hj's : j' ∉ s := fun h ↦ hj'v (hs ▸ Finset.mem_coe.2 h)
  have hyA : activeSet (facetPairing i u) c y = ↑(insert j' (s.erase j₀)) := by
    rw [hy, Finset.coe_insert, Finset.coe_erase, hs]
  have hyP := extremePoints_subset y.property
  have hyv : (y : StrongDual ℝ V) ≠ v := fun h ↦ hΔ.edgeEnd_ne hi (Subtype.ext h)
  refine ⟨y, (hΔ.isSmoothVertex v hv |>.mem_extremePoints_facetPolyhedron_cornerChop_iff hi hs hε0
    hε).2 (Or.inl ⟨y.property, hyv⟩), j', hj's, y.property, hyA, ?_⟩
  ext (_ | l)
  · -- The new facet would force the facet `j'` through `y` to be inactive there.
    simp only [none_mem_activeSet_cornerChop_iff, Finset.coe_map, Function.Embedding.some_apply,
      mem_image, Finset.mem_coe, reduceCtorEq, and_false, exists_false, iff_false]
    intro hdepth
    refine (hε y (fun j _ ↦ mem_facetPolyhedron.1 hyP j) hdepth.le j' hj's).ne' ?_
    exact mem_activeSet_facetPairing.1 (hyA ▸ Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  · rw [some_mem_activeSet_cornerChop_iff, hyA]
    simp

/-- **The exceptional divisor meets every pulled-back divisor trivially.** Let `v` be a smooth
vertex of `Δ` in an integral lattice, at which the facets `s` meet. For every sufficiently small
`ε > 0`, in the facet ring of the polyhedron chopped at depth `ε` the exceptional generator
`E = D none` annihilates the blowdown pullback `π(D j) = D (some j) + [j ∈ s] E` of every
generator. -/
theorem IsSmoothVertex.eventually_mk_X_none_mul_cornerChopPullback (hi : IsIntegralLattice i)
    {v : StrongDual ℝ V} (hv : IsSmoothVertex i u c v) (hvP : v ∈ facetPolyhedron i u c)
    (hs : (s : Set ι) = activeSet (facetPairing i u) c v) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ j,
      Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
          (X none) * Ideal.Quotient.mk _ (cornerChopPullback s k (X j)) = 0 := by
  filter_upwards [hv.eventually_isNonface_cornerChop_insertNone_iff hi hvP hs] with ε hnone j
  exact mk_X_none_mul_cornerChopPullback_X k hv hs
    (fun l hl ↦ (hnone {l}).2 fun h ↦ hl (h.subset (Finset.mem_singleton_self l))) j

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
    nhdsWithin_le_nhds, hsv.eventually_isNonface_cornerChop_insertNone_iff hi hvP hs]
    with ε (hε0 : 0 < ε) hε hnone hΔ'
  have hcard : s.card = finrank ℝ V := by
    rw [← ncard_coe_finset, hs, hsv.ncard_activeSet, hi.finrank_eq]
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (hcard ▸ hV)
  obtain ⟨x, hx, hxA⟩ := exists_mem_extremePoints_cornerChop_activeSet_eq hi hsv hs hε0 hε hj₀
  -- The monomial of the new vertex is `E ∏_{j ∈ s, j ≠ j₀} D (some j) = (-1)ⁿ⁻¹ Eⁿ`.
  rw [← hΔ'.mk_activeMonomial_eq_pointClass hi ⟨x, hx⟩, activeMonomial_eq_prod hxA.symm,
    Finset.prod_insertNone, map_mul, map_prod, mk_X_none_mul_prod_X_some k hsv hs
      (fun l hl ↦ (hnone {l}).2 fun h ↦ hl (h.subset (Finset.mem_singleton_self l)))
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
    nhdsWithin_le_nhds, hsv.eventually_isNonface_cornerChop_insertNone_iff hi hvP hs,
    hsv.eventually_facetIdeal_le_comap_cornerChopPullback (k := k) hi hvP hs]
    with ε (hε0 : 0 < ε) hε hnone hle hΔ' p hp
  have hcard : s.card = finrank ℝ V := by
    rw [← ncard_coe_finset, hs, hsv.ncard_activeSet, hi.finrank_eq]
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (hcard ▸ hV)
  obtain ⟨y, hy', j', hj's, hy, hyA, hyA'⟩ :=
    hΔ.exists_edgeEnd_mem_extremePoints_cornerChop hi hv hs hε0 hε hj₀
  -- Replace `p` by the monomial of `y`, which represents the same class.
  have hpy : Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
      (cornerChopPullback s k p) = Ideal.Quotient.mk _
        (cornerChopPullback s k (∏ l ∈ insert j' (s.erase j₀), X l)) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    refine hle (Ideal.Quotient.eq.1 ?_)
    rw [hp, ← activeMonomial_eq_prod hyA.symm, hΔ.mk_activeMonomial_eq_pointClass hi ⟨y, hy⟩]
  have hj'E := mk_X_none_mul_X_some_eq_zero k
    ((hnone {j'}).2 fun h ↦ hj's (h.subset (Finset.mem_singleton_self j')))
  rw [mul_comm] at hj'E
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
  generalize s.erase j₀ = T
  induction T using Finset.induction_on with
  | empty => rfl
  | insert l T hl ih =>
    rw [Finset.prod_insert hl, Finset.prod_insert hl]
    linear_combination (Ideal.Quotient.mk _ (X (some l)) + Ideal.Quotient.mk _ (X none)) * ih +
      (∏ l ∈ T, Ideal.Quotient.mk (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) k)
        (X (some l))) * hj'E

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
  filter_upwards [self_mem_nhdsWithin, hsv.eventually_mk_X_none_mul_cornerChopPullback ℝ hi hvP hs,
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
      ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_add, map_smul]
    rfl
  have hxE : f x * E = 0 := by
    have hfx : f x = Ideal.Quotient.mk
        (facetIdeal i (cornerChopNormal u s) (cornerChopSupport c s ε) ℝ)
        (cornerChopPullback s ℝ (-supportClass c)) := rfl
    have hneg : -supportClass c = ∑ j, C (-c j) * X j := by
      simp [supportClass_def, ← Finset.sum_neg_distrib]
    rw [hfx, hneg, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul, map_mul, MvPolynomial.algHom_C, mul_assoc, mul_comm _ E, hE j, mul_zero]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (hΔ.pointClass ℝ hi)
  have hfpt : f (hΔ.pointClass ℝ hi) = hΔ'.pointClass ℝ hi := by
    rw [← hq]
    exact hpt hΔ' q hq
  rw [hsc, (Commute.all _ _).add_pow_eq_pow_add_pow_of_mul_eq_zero
      (by rw [mul_smul_comm, hxE, smul_zero]) hV.ne', ← map_pow, h,
    map_smul, hfpt, smul_pow, hEpow hΔ', smul_smul, ← add_smul, ← hvol,
    ENNReal.toReal_add (hΔ'.dualMeasure_facetPolyhedron_lt_top hi).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
  congr 1
  -- `(-ε)ⁿ (-1)ⁿ⁻¹ = -εⁿ`.
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hV.ne'
  have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hm, Nat.add_sub_cancel, neg_pow ε]
  linear_combination (-ε ^ (m + 1)) * h1

end CornerChop

end TauCeti.Toric
