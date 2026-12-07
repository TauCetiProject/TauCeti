/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Cancellation

/-!
# The torsion after cancelling a pair of generators of a graded matrix complex

Let `D : Matrix ι ι R` be a square matrix over a commutative ring, read by rows as the
differential of a complex of free modules on the generators `ι` graded by `ZMod 2`
(`TauCeti.gradedMatrixComplex`), and let `p`, `q` be two generators whose entry `a = D p q` is a
unit. Gaussian elimination cancels the pair: the complex of the Schur complement
`Matrix.cancelPair D p q` on the remaining generators maps to the complex of `D` by the chain map
`TauCeti.gradedMatrixComplexCancelPairHom`, which sends each remaining generator `j` to
`j - D j q a⁻¹ p`.

This is the elementary change of a two-periodic Floer–Novikov or Morse–Novikov complex when two
generators are born or die in a one-parameter family, the entry `a` collecting the trajectories
between them. The componentwise torsions of the two complexes, in any enumerations of their
generators, differ by `a⁻¹` when `p` is odd and by `a` when `p` is even, up to an element `ε` with
`ε * ε = 1`
(`TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
`TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even`). This follows
from the cancellation theorems for based two-periodic complexes
(`HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_one_zero`,
`HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_zero_one`), applied in the
bases of generators enumerated with the cancelled generator first; changing to any other
enumeration multiplies the torsion by a sign
(`HomologicalComplex.componentwiseParityTorsion_reindex_eq_reindex_mul_sign`).

The element `ε` is a sign in each residue field of `Q`, and these signs can differ between residue
fields. The componentwise sign-refined torsions
(`HomologicalComplex.componentwiseSignRefinedParityTorsion`) differ by the same factor `a⁻¹` or `a`
up to a single sign `s = ±1` of `ℤ`, the same in every residue field, which only depends on the
enumerations of the generators
(`TauCeti.exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
`TauCeti.exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_even`). This
follows from the exact cancellation theorems for the sign-refined torsion of based two-periodic
complexes (`HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_of_cancel_one_zero`,
`HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_of_cancel_zero_one`).

## Main results

* `TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
  `TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even`: the
  componentwise torsions before and after cancelling a pair.
* `TauCeti.exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
  `TauCeti.exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_even`: the
  componentwise sign-refined torsions before and after cancelling a pair, up to a global sign.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.18 (sign-refined
  torsions).
-/

public section

noncomputable section

open CategoryTheory Matrix Module

namespace TauCeti

section Torsion

/-! ### The torsion after cancelling a pair -/

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι] {e : ι → ZMod 2}
  {D : Matrix ι ι R} {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0} {p q : ι}

/-- Every degree is that of `p` or that of `q`, which follows it. -/
private theorem eq_or_eq_add_one_of_ne {a b : ZMod 2} (h : b ≠ a) : b = a + 1 := by
  revert a b
  decide

/-- The degrees of `p` and of `q`, which follows it, are distinct. -/
private theorem ne_add_one_self (a : ZMod 2) : a ≠ a + 1 := by
  revert a
  decide

variable (e p q) in
/-- The one of `p` and `q` that has degree `k`, when `q` has the degree following that of `p`. -/
private def pivot (k : ZMod 2) : ι := if e p = k then p else q

omit [Fintype ι] [DecidableEq ι] in
private theorem pivot_eq_left {k : ZMod 2} (hk : e p = k) : pivot e p q k = p := ite_eq_left hk

omit [Fintype ι] [DecidableEq ι] in
private theorem pivot_eq_right {k : ZMod 2} (hk : e p ≠ k) : pivot e p q k = q :=
  ite_eq_right hk

omit [Fintype ι] [DecidableEq ι] in
private theorem degree_pivot (hpq : e q = e p + 1) (k : ZMod 2) : e (pivot e p q k) = k := by
  by_cases hk : e p = k
  · rw [pivot_eq_left hk, hk]
  · rw [pivot_eq_right hk, hpq, ← eq_or_eq_add_one_of_ne (Ne.symm hk)]

omit [Fintype ι] [DecidableEq ι] in
private theorem ne_pivot {k : ZMod 2} (j : {j // j ≠ p ∧ j ≠ q}) :
    (j : ι) ≠ pivot e p q k := by
  by_cases hk : e p = k
  · rw [pivot_eq_left hk]; exact j.property.left
  · rw [pivot_eq_right hk]; exact j.property.right

/-- The generators of degree `k`: the pivot of degree `k` and the remaining generators of
degree `k`. -/
private def pivotEquiv (hpq : e q = e p + 1) (k : ZMod 2) :
    Option {j : {j // j ≠ p ∧ j ≠ q} // e j = k} ≃ {i // e i = k} where
  toFun x := x.elim ⟨pivot e p q k, degree_pivot hpq k⟩ fun j ↦ ⟨j.val, j.property⟩
  invFun i := if h : (i : ι) = pivot e p q k then none else
    some ⟨⟨i, fun hp ↦ h (by rw [hp, pivot_eq_left (hp ▸ i.property)]), fun hq ↦ h <| by
      rw [hq, pivot_eq_right fun hp ↦ ?_]
      exact ne_add_one_self _ (hpq.symm.trans (hq ▸ i.property |>.trans hp.symm)).symm⟩,
      i.property⟩
  left_inv x := by
    cases x with
    | none => simp
    | some j => simp [ne_pivot j.val]
  right_inv i := by
    by_cases h : (i : ι) = pivot e p q k
    · simp only [h, dite_true, Option.elim_none]
      exact Subtype.ext h.symm
    · simp [h]

/-- An enumeration of the generators of degree `k` beginning with the pivot. -/
private def pivotEnum (hpq : e q = e p + 1) (k : ZMod 2) :
    {i // e i = k} ≃ Fin (Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k} + 1) :=
  (pivotEquiv hpq k).symm.trans ((Equiv.optionCongr (Fintype.equivFin _)).trans
    (finSuccEquiv _).symm)

private theorem pivotEnum_symm_zero (hpq : e q = e p + 1) (k : ZMod 2) :
    (pivotEnum hpq k).symm 0 = ⟨pivot e p q k, degree_pivot hpq k⟩ := by
  simp [pivotEnum, pivotEquiv, ← Equiv.optionCongr_symm]

private theorem pivotEnum_symm_succ (hpq : e q = e p + 1) (k : ZMod 2)
    (l : Fin (Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k})) :
    (pivotEnum hpq k).symm l.succ =
      ⟨((Fintype.equivFin _).symm l : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}).val,
        ((Fintype.equivFin _).symm l).property⟩ := by
  simp [pivotEnum, pivotEquiv, ← Equiv.optionCongr_symm]

/-- The comparison map sends a remaining generator `j` to `j` minus a multiple of `p`. -/
private theorem cancelPairHom_f_basis (ha : IsUnit (D p q)) (k : ZMod 2)
    (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}) :
    ((gradedMatrixComplexCancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
        gradedMatrixComplexBasis e D hD hDD k ⟨j.val, j.property⟩ =
      -∑ m : {m // e m = k}, (if (m : ι) = p then D j q * Ring.inverse (D p q) else 0) •
        gradedMatrixComplexBasis e D hD hDD k m := by
  rw [gradedMatrixComplexCancelPairHom_f_basis]
  simp only [cancelPairInclusion_apply, sub_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (⟨j.val, j.property⟩ : {m // e m = k}) (fun m _ hm ↦ by
    rw [ite_eq_right fun h ↦ hm (Subtype.ext h.symm), zero_smul]) (by simp)]
  simp

/-- In the degree of `p`, the comparison map sends a remaining generator `j` to `j` up to a
multiple of `p`. -/
private theorem cancelPairHom_f_basis_sub_mem (ha : IsUnit (D p q)) (hpq : e q = e p + 1)
    {k : ZMod 2} (hk : e p = k) (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}) :
    ((gradedMatrixComplexCancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
        gradedMatrixComplexBasis e D hD hDD k ⟨j.val, j.property⟩ ∈
      R ∙ gradedMatrixComplexBasis e D hD hDD k ⟨pivot e p q k, degree_pivot hpq k⟩ := by
  rw [cancelPairHom_f_basis]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m _ ↦ ?_)
  split_ifs with hm
  · have : m = ⟨pivot e p q k, degree_pivot hpq k⟩ :=
      Subtype.ext (hm.trans (pivot_eq_left hk).symm)
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [zero_smul]
    exact zero_mem _

/-- In the degree of `q`, the comparison map sends a remaining generator `j` to `j`. -/
private theorem cancelPairHom_f_basis_sub_eq_zero (ha : IsUnit (D p q)) {k : ZMod 2}
    (hk : e p ≠ k) (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}) :
    ((gradedMatrixComplexCancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
        gradedMatrixComplexBasis e D hD hDD k ⟨j.val, j.property⟩ = 0 := by
  rw [cancelPairHom_f_basis, neg_eq_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [ite_eq_right fun (hm : (m : ι) = p) ↦ hk (hm ▸ m.property), zero_smul]

omit [DecidableEq ι] in
/-- The coordinate along the pivot `q` of the differential of the pivot `p` is the entry `D p q`. -/
private theorem repr_d_basis_pivot (hpq : e q = e p + 1) {k k' : ZMod 2} (hk : e p = k)
    (hk' : e q = k') :
    (gradedMatrixComplexBasis e D hD hDD k').repr
        (((gradedMatrixComplex e D hD hDD).d k k').hom
          (gradedMatrixComplexBasis e D hD hDD k ⟨pivot e p q k, degree_pivot hpq k⟩))
        ⟨pivot e p q k', degree_pivot hpq k'⟩ = D p q := by
  classical
  have hp : (⟨pivot e p q k, degree_pivot hpq k⟩ : {i // e i = k}) = ⟨p, hk⟩ :=
    Subtype.ext (pivot_eq_left hk)
  have hq : (⟨pivot e p q k', degree_pivot hpq k'⟩ : {i // e i = k'}) = ⟨q, hk'⟩ :=
    Subtype.ext (pivot_eq_right fun h ↦ ne_add_one_self _ (h.trans (hk'.symm.trans hpq)))
  rw [hp, hq, ← LinearMap.toMatrix_apply, toMatrix_gradedMatrixComplex_d, transpose_apply,
    submatrix_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Over the zero ring every torsion identity holds. -/
private theorem exists_mul_self_eq_one_of_subsingleton [Subsingleton R] {Q : Type*} [CommRing Q]
    (f : R →+* Q)
    (x y z : Q) : ∃ ε : Q, ε * ε = 1 ∧ x = ε * y * z := by
  have : Subsingleton Q := subsingleton_of_zero_eq_one (by
    rw [← map_zero f, ← map_one f, Subsingleton.elim (0 : R) 1])
  exact ⟨1, mul_one 1, Subsingleton.elim _ _⟩

variable {S : Matrix {j // j ≠ p ∧ j ≠ q} {j // j ≠ p ∧ j ≠ q} R}
  {hS : ∀ j l, S j l ≠ 0 → e l = e j + 1} {hSS : S * S = 0} {n n' : ZMod 2 → ℕ}
  (σ : ∀ k, {i // e i = k} ≃ Fin (n k))
  (τ : ∀ k, {j : {j // j ≠ p ∧ j ≠ q} // e j = k} ≃ Fin (n' k))
  {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q] (f : R →+* Q)

/-- A torsion identity in the bases enumerated with the pivots first holds, up to a sign, in any
enumerations. -/
private theorem exists_componentwiseParityTorsion_eq_of_pivot (hpq : e q = e p + 1) {x : Q}
    (h : ∃ ε : Q, ε * ε = 1 ∧ (gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k)) f =
      ε * x * (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex
          (Fintype.equivFin _)) f) :
    ∃ ε : Q, ε * ε = 1 ∧ (gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ε * x * (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  obtain ⟨ε, hε, h⟩ := h
  obtain rfl : n = fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k} + 1 :=
    funext fun k ↦ by simpa using Fintype.card_congr ((σ k).symm.trans (pivotEnum hpq k))
  obtain rfl : n' = fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k} :=
    funext fun k ↦ by simpa using (Fintype.card_congr (τ k)).symm
  rw [HomologicalComplex.componentwiseParityTorsion_reindex_eq_reindex_mul_sign _ σ (pivotEnum hpq),
    h, HomologicalComplex.componentwiseParityTorsion_reindex_eq_reindex_mul_sign _
      (fun k ↦ Fintype.equivFin {i // (e ∘ Subtype.val) i = k}) τ]
  -- Both reorderings contribute the image in `Q` of a unit of `ℤ`, whose square is `1`.
  suffices key : ∀ (s s' : ℤˣ) (y : Q), ∃ ε' : Q, ε' * ε' = 1 ∧
      ε * x * (y * ((s' : ℤ) : Q)) * ((s : ℤ) : Q) = ε' * x * y from key _ _ _
  intro s s' y
  have hsq (u : ℤˣ) : ((u : ℤ) : Q) * u = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨ε * s * s', ?_, by ring⟩
  rw [show ε * s * s' * (ε * s * s') = ε * ε * (s * s) * (s' * s') by ring, hε, hsq, hsq,
    one_mul, one_mul]

omit [DecidableEq ι] in
/-- The hypotheses of the cancellation theorems for based two-periodic complexes, in the bases
enumerated with the pivots first: the comparison map sends each remaining generator to itself up to
a multiple of `p` in the degree `k` of `p`, and exactly to itself in the degree `k'` of `q`, and the
coordinate along `q` of the differential of `p` is `D p q`. -/
private theorem cancelPairHom_hypotheses [DecidableEq ι] (ha : IsUnit (D p q))
    (hpq : e q = e p + 1) {k k' : ZMod 2} (hk : e p = k) (hk' : e q = k') :
    (∀ l, ((gradedMatrixComplexCancelPairHom hD hDD ha).f k).hom
        ((gradedMatrixComplexBasis (e ∘ Subtype.val) (D.cancelPair p q)
          (gradedMatrix_degree_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) k).reindex
            (Fintype.equivFin _) l) -
        (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) l.succ ∈
      R ∙ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) 0) ∧
    (∀ l, ((gradedMatrixComplexCancelPairHom hD hDD ha).f k').hom
        ((gradedMatrixComplexBasis (e ∘ Subtype.val) (D.cancelPair p q)
          (gradedMatrix_degree_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) k').reindex
            (Fintype.equivFin _) l) -
        (gradedMatrixComplexBasis e D hD hDD k').reindex (pivotEnum hpq k') l.succ ∈
      R ∙ ((gradedMatrixComplex e D hD hDD).d k k').hom
        ((gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) 0)) ∧
    ((gradedMatrixComplexBasis e D hD hDD k').reindex (pivotEnum hpq k')).repr
        (((gradedMatrixComplex e D hD hDD).d k k').hom
          ((gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) 0)) 0 = D p q := by
  refine ⟨fun l ↦ ?_, fun l ↦ ?_, ?_⟩
  · simp only [Basis.reindex_apply, pivotEnum_symm_succ, pivotEnum_symm_zero]
    exact cancelPairHom_f_basis_sub_mem ha hpq hk _
  · simp only [Basis.reindex_apply, pivotEnum_symm_succ]
    convert Submodule.zero_mem _ using 1
    exact cancelPairHom_f_basis_sub_eq_zero ha (by rw [← hk', hpq]; exact ne_add_one_self _) _
  · rw [Basis.repr_reindex_apply, Basis.reindex_apply, pivotEnum_symm_zero, pivotEnum_symm_zero]
    exact repr_d_basis_pivot hpq hk hk'

/-- **The torsion after cancelling a pair joined by the odd-to-even differential.** Let the
generator `p` be odd and let the entry `a = D p q` be a unit. Then, for the componentwise torsions
along `f` of the complex of `D` and of the complex of the Schur complement `S` of `a`, in any
enumerations of their generators, `τ(D) = ε · f a⁻¹ · τ(S)` for some `ε` with `ε * ε = 1`. -/
theorem exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd
    (hSD : S = D.cancelPair p q) (ha : IsUnit (D p q)) (hp : e p = 1) :
    ∃ ε : Q, ε * ε = 1 ∧ (gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ε * f (Ring.inverse (D p q)) *
        (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseParityTorsion
          (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  subst hSD
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact exists_mul_self_eq_one_of_subsingleton f _ _ _
  have hpq : e q = e p + 1 := hD p q ha.ne_zero
  obtain ⟨h₁, h₀, hrepr⟩ := cancelPairHom_hypotheses (hD := hD) (hDD := hDD) (k' := 0) ha hpq hp
    (by rw [hpq, hp]; decide)
  refine exists_componentwiseParityTorsion_eq_of_pivot σ τ f hpq ?_
  obtain ⟨ε, hε, h⟩ := HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_one_zero
    (C := gradedMatrixComplex e D hD hDD)
    (D := gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q) hS hSS)
    (n := fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k})
    (c := fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k))
    (e := fun k ↦ (gradedMatrixComplexBasis _ _ hS hSS k).reindex (Fintype.equivFin _))
    (φ := gradedMatrixComplexCancelPairHom hD hDD ha) h₁ h₀ f (by rw [hrepr]; exact ha.map f)
  refine ⟨ε, hε, h.trans ?_⟩
  congr 2
  refine (Units.eq_inv_of_mul_eq_one_left ?_).symm
  rw [IsUnit.unit_spec, hrepr, ← map_mul, Ring.mul_inverse_cancel _ ha, map_one]

/-- **The torsion after cancelling a pair joined by the even-to-odd differential.** Let the
generator `p` be even and let the entry `a = D p q` be a unit. Then, for the componentwise torsions
along `f` of the complex of `D` and of the complex of the Schur complement `S` of `a`, in any
enumerations of their generators, `τ(D) = ε · f a · τ(S)` for some `ε` with `ε * ε = 1`. -/
theorem exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even
    (hSD : S = D.cancelPair p q) (ha : IsUnit (D p q)) (hp : e p = 0) :
    ∃ ε : Q, ε * ε = 1 ∧ (gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ε * f (D p q) * (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseParityTorsion
          (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  subst hSD
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact exists_mul_self_eq_one_of_subsingleton f _ _ _
  have hpq : e q = e p + 1 := hD p q ha.ne_zero
  obtain ⟨h₀, h₁, hrepr⟩ := cancelPairHom_hypotheses (hD := hD) (hDD := hDD) (k' := 1) ha hpq hp
    (by rw [hpq, hp]; decide)
  refine exists_componentwiseParityTorsion_eq_of_pivot σ τ f hpq ?_
  obtain ⟨ε, hε, h⟩ := HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_zero_one
    (C := gradedMatrixComplex e D hD hDD)
    (D := gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q) hS hSS)
    (n := fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k})
    (c := fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k))
    (e := fun k ↦ (gradedMatrixComplexBasis _ _ hS hSS k).reindex (Fintype.equivFin _))
    (φ := gradedMatrixComplexCancelPairHom hD hDD ha) h₀ h₁ f (by rw [hrepr]; exact ha.map f)
  rw [hrepr] at h
  exact ⟨ε, hε, h⟩

/-! ### The sign-refined torsion after cancelling a pair -/

omit [Fintype ι] [DecidableEq ι] in
/-- Over the zero ring every sign-refined torsion identity holds. -/
private theorem exists_units_int_of_subsingleton [Subsingleton R] {Q : Type*} [CommRing Q]
    (f : R →+* Q) (x y z : Q) : ∃ s : ℤˣ, x = ((s : ℤ) : Q) * y * z := by
  have : Subsingleton Q := subsingleton_of_zero_eq_one (by
    rw [← map_zero f, ← map_one f, Subsingleton.elim (0 : R) 1])
  exact ⟨1, Subsingleton.elim _ _⟩

/-- A sign-refined torsion identity in the bases enumerated with the pivots first holds, up to a
global sign, in any enumerations. -/
private theorem exists_componentwiseSignRefinedParityTorsion_eq_of_pivot (hpq : e q = e p + 1)
    {x : Q}
    (h : (gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k)) f =
      x * (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseSignRefinedParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex
          (Fintype.equivFin _)) f) :
    ∃ s : ℤˣ, (gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ((s : ℤ) : Q) * x *
        (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseSignRefinedParityTorsion
          (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  obtain rfl : n = fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k} + 1 :=
    funext fun k ↦ by simpa using Fintype.card_congr ((σ k).symm.trans (pivotEnum hpq k))
  obtain rfl : n' = fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k} :=
    funext fun k ↦ by simpa using (Fintype.card_congr (τ k)).symm
  rw [HomologicalComplex.componentwiseSignRefinedParityTorsion_reindex_eq_reindex_mul_sign _ σ
      (pivotEnum hpq), h,
    HomologicalComplex.componentwiseSignRefinedParityTorsion_reindex_eq_reindex_mul_sign _
      (fun k ↦ Fintype.equivFin {i // (e ∘ Subtype.val) i = k}) τ]
  -- Both reorderings contribute the image in `Q` of a unit of `ℤ`, and so does their product.
  suffices key : ∀ (s s' : ℤˣ) (y : Q), ∃ s'' : ℤˣ,
      x * (y * ((s' : ℤ) : Q)) * ((s : ℤ) : Q) = ((s'' : ℤ) : Q) * x * y from key _ _ _
  exact fun s s' y ↦ ⟨s' * s, by push_cast; ring⟩

/-- **The sign-refined torsion after cancelling a pair joined by the odd-to-even differential.**
Let the generator `p` be odd and let the entry `a = D p q` be a unit. Then, for the componentwise
sign-refined torsions along `f` of the complex of `D` and of the complex of the Schur complement
`S` of `a`, in any enumerations of their generators, `τ'(D) = s · f a⁻¹ · τ'(S)` for a sign
`s = ±1`, the same in every residue field of `Q`, fixed by the enumerations. -/
theorem exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_odd
    (hSD : S = D.cancelPair p q) (ha : IsUnit (D p q)) (hp : e p = 1) :
    ∃ s : ℤˣ, (gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ((s : ℤ) : Q) * f (Ring.inverse (D p q)) *
        (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseSignRefinedParityTorsion
          (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  subst hSD
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact exists_units_int_of_subsingleton f _ _ _
  have hpq : e q = e p + 1 := hD p q ha.ne_zero
  obtain ⟨h₁, h₀, hrepr⟩ := cancelPairHom_hypotheses (hD := hD) (hDD := hDD) (k' := 0) ha hpq hp
    (by rw [hpq, hp]; decide)
  refine exists_componentwiseSignRefinedParityTorsion_eq_of_pivot σ τ f hpq ?_
  have hu : IsUnit (f (((gradedMatrixComplexBasis e D hD hDD 0).reindex (pivotEnum hpq 0)).repr
      (((gradedMatrixComplex e D hD hDD).d 1 0).hom
        ((gradedMatrixComplexBasis e D hD hDD 1).reindex (pivotEnum hpq 1) 0)) 0)) := by
    rw [hrepr]; exact ha.map f
  refine (HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_of_cancel_one_zero
    (C := gradedMatrixComplex e D hD hDD)
    (D := gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q) hS hSS)
    (n := fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k})
    (c := fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k))
    (e := fun k ↦ (gradedMatrixComplexBasis _ _ hS hSS k).reindex (Fintype.equivFin _))
    (φ := gradedMatrixComplexCancelPairHom hD hDD ha) h₁ h₀ f hu).trans ?_
  congr 1
  refine (Units.eq_inv_of_mul_eq_one_left ?_).symm
  rw [IsUnit.unit_spec, hrepr, ← map_mul, Ring.mul_inverse_cancel _ ha, map_one]

/-- **The sign-refined torsion after cancelling a pair joined by the even-to-odd differential.**
Let the generator `p` be even and let the entry `a = D p q` be a unit. Then, for the componentwise
sign-refined torsions along `f` of the complex of `D` and of the complex of the Schur complement
`S` of `a`, in any enumerations of their generators, `τ'(D) = s · f a · τ'(S)` for a sign
`s = ±1`, the same in every residue field of `Q`, fixed by the enumerations. -/
theorem exists_componentwiseSignRefinedParityTorsion_gradedMatrixComplex_eq_of_cancel_even
    (hSD : S = D.cancelPair p q) (ha : IsUnit (D p q)) (hp : e p = 0) :
    ∃ s : ℤˣ, (gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (σ k)) f =
      ((s : ℤ) : Q) * f (D p q) *
        (gradedMatrixComplex (e ∘ Subtype.val) S hS hSS).componentwiseSignRefinedParityTorsion
          (fun k ↦ (gradedMatrixComplexBasis (e ∘ Subtype.val) S hS hSS k).reindex (τ k)) f := by
  subst hSD
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact exists_units_int_of_subsingleton f _ _ _
  have hpq : e q = e p + 1 := hD p q ha.ne_zero
  obtain ⟨h₀, h₁, hrepr⟩ := cancelPairHom_hypotheses (hD := hD) (hDD := hDD) (k' := 1) ha hpq hp
    (by rw [hpq, hp]; decide)
  refine exists_componentwiseSignRefinedParityTorsion_eq_of_pivot σ τ f hpq ?_
  have h := HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_of_cancel_zero_one
    (C := gradedMatrixComplex e D hD hDD)
    (D := gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q) hS hSS)
    (n := fun k ↦ Fintype.card {j : {j // j ≠ p ∧ j ≠ q} // e j = k})
    (c := fun k ↦ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k))
    (e := fun k ↦ (gradedMatrixComplexBasis _ _ hS hSS k).reindex (Fintype.equivFin _))
    (φ := gradedMatrixComplexCancelPairHom hD hDD ha) h₀ h₁ f (by rw [hrepr]; exact ha.map f)
  rwa [hrepr] at h

end Torsion

end TauCeti
