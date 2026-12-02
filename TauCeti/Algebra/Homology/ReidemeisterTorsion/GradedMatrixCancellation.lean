/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Cancellation

import Mathlib.Tactic.NoncommRing

/-!
# Cancelling a pair of generators of a graded matrix complex

Let `D : Matrix ι ι R` be a square matrix over a ring, read by rows as the differential of a
complex of free modules on the generators `ι` when the ring is commutative
(`TauCeti.gradedMatrixComplex`), and let `p`, `q` be two generators whose entry `a = D p q` is a
unit. Writing `D` in the block form
`[[a, v], [w, N]]` with respect to the pair `(p, q)`, Gaussian elimination cancels the pair: the
**Schur complement** `N - w a⁻¹ v` (`Matrix.cancelPair`), on the remaining generators
`{j // j ≠ p ∧ j ≠ q}`, has entries

`D j l - D j q * a⁻¹ * D p l`.

It squares to zero when `D` does (`Matrix.cancelPair_mul_self`), and it raises degrees by one
when `D` does (`TauCeti.gradedMatrix_degree_cancelPair`), so it is again the differential of a
complex of free modules. The matrix sending each remaining generator `j` to `j - D j q a⁻¹ p`
gives a chain map from that complex to the complex of `D`, which is how the two complexes are
compared.

For complexes graded by `ZMod 2` this is the elementary change of a two-periodic Floer–Novikov
or Morse–Novikov complex when two generators are born or die in a one-parameter family, the entry
`a` collecting the trajectories between them. The componentwise torsions of the two complexes, in
any enumerations of their generators, differ by `a⁻¹` when `p` is odd and by `a` when `p` is even,
up to an element `ε` with `ε * ε = 1`
(`TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
`TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even`). This follows
from the cancellation theorems for based two-periodic complexes
(`HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_one_zero`,
`HomologicalComplex.exists_componentwiseParityTorsion_eq_of_cancel_zero_one`), applied in the
bases of generators enumerated with the cancelled generator first; changing to any other
enumeration multiplies the torsion by a sign.

## Main definitions

* `Matrix.cancelPair D p q`: the Schur complement of the entry `D p q`, on the generators other
  than `p` and `q`.

## Main results

* `Matrix.cancelPair_mul_self`: the Schur complement squares to zero.
* `TauCeti.gradedMatrix_degree_cancelPair`: it raises degrees by one.
* `TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd`,
  `TauCeti.exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even`: the
  componentwise torsions before and after cancelling a pair.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
-/

public section

noncomputable section

open CategoryTheory Module

namespace Matrix

variable {ι R : Type*} [Ring R]

/-- **Cancelling a pair of generators.** The Schur complement `N - w a⁻¹ v` of the entry
`a = D p q` of a square matrix `D`, in the block form `[[a, v], [w, N]]` with respect to the pair
`(p, q)`: the matrix on the generators other than `p` and `q` with entries
`D j l - D j q * a⁻¹ * D p l`, the inverse being `Ring.inverse`. -/
def cancelPair (D : Matrix ι ι R) (p q : ι) :
    Matrix {j // j ≠ p ∧ j ≠ q} {j // j ≠ p ∧ j ≠ q} R :=
  of fun j l ↦ D j l - D j q * Ring.inverse (D p q) * D p l

/-- The entries of the Schur complement of `D p q`. -/
@[simp]
theorem cancelPair_apply (D : Matrix ι ι R) (p q : ι) (j l : {j // j ≠ p ∧ j ≠ q}) :
    D.cancelPair p q j l = D j l - D j q * Ring.inverse (D p q) * D p l :=
  (rfl)

variable [Fintype ι] [DecidableEq ι] {D : Matrix ι ι R} {p q : ι}

/-- A sum over the generators other than `p` and `q` of a function vanishing at `p` and `q` is
the sum over all generators. -/
private theorem sum_subtype_ne_ne {F : ι → R} (hp : F p = 0) (hq : F q = 0) :
    ∑ j : {j // j ≠ p ∧ j ≠ q}, F j = ∑ j, F j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j ↦ j ≠ p ∧ j ≠ q) (by simp) F,
    Finset.sum_filter_of_ne]
  rintro j - hj
  exact ⟨fun h ↦ hj (h ▸ hp), fun h ↦ hj (h ▸ hq)⟩

/-- **The Schur complement of a differential is a differential.** If `D * D = 0` and the entry
`D p q` is a unit, then the Schur complement of `D p q` squares to zero. -/
theorem cancelPair_mul_self (hDD : D * D = 0) (ha : IsUnit (D p q)) :
    D.cancelPair p q * D.cancelPair p q = 0 := by
  ext j l
  have hD (x y : ι) : ∑ m, D x m * D m y = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDD x) y
  set u := Ring.inverse (D p q)
  have hu : D p q * u = 1 := Ring.mul_inverse_cancel _ ha
  have hu' : u * D p q = 1 := Ring.inverse_mul_cancel _ ha
  -- Each term is a function of the generator `m`, which vanishes at `p` and at `q`.
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [cancelPair_apply]
  rw [sum_subtype_ne_ne (F := fun m ↦ (D j m - D j q * u * D p m) * (D m l - D m q * u * D p l))
    (by rw [hu, one_mul, sub_self, mul_zero])
    (by rw [mul_assoc (D j q), hu', mul_one, sub_self, zero_mul])]
  calc ∑ m, (D j m - D j q * u * D p m) * (D m l - D m q * u * D p l)
      = ∑ m, D j m * D m l - D j q * u * ∑ m, D p m * D m l - (∑ m, D j m * D m q) * u * D p l +
          D j q * u * (∑ m, D p m * D m q) * u * D p l := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by noncomm_ring
    _ = 0 := by simp [hD]

end Matrix

namespace TauCeti

open Matrix

section Degree

variable {ι R A : Type*} [Ring R] [AddRightCancelSemigroup A] [One A] {e : ι → A}
  {D : Matrix ι ι R} {p q : ι}

/-- If `D` raises degrees by one, then so does the Schur complement of its entry `D p q`: this is
the degree hypothesis of `TauCeti.gradedMatrixComplex` for the cancelled matrix. -/
theorem gradedMatrix_degree_cancelPair (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
    (j l : {j // j ≠ p ∧ j ≠ q}) (h : D.cancelPair p q j l ≠ 0) : e l = e j + 1 := by
  by_cases hjl : D j l = 0
  · have : Nontrivial R := nontrivial_of_ne _ _ h
    rw [cancelPair_apply, hjl, zero_sub, neg_ne_zero] at h
    -- The entry is `-(D j q * a⁻¹ * D p l)`, so `D j q`, `a⁻¹` and `D p l` are all nonzero; in
    -- particular `a` is a unit, since `Ring.inverse` vanishes on the other elements.
    have hq := hD j q (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have hl := hD p l (right_ne_zero_of_mul h)
    have ha : IsUnit (D p q) := by_contra fun ha ↦
      right_ne_zero_of_mul (left_ne_zero_of_mul h) (Ring.inverse_non_unit _ ha)
    rw [hl, add_right_cancel (hq.symm.trans (hD p q ha.ne_zero))]
  · exact hD j l hjl

end Degree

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

/-- The matrix of the comparison map: it sends each generator `j` other than `p` and `q` to
`j - D j q a⁻¹ p`. -/
private def cancelPairInclusion (D : Matrix ι ι R) (p q : ι) :
    Matrix {j // j ≠ p ∧ j ≠ q} ι R :=
  of fun j k ↦ (if (j : ι) = k then 1 else 0) - if k = p then D j q * Ring.inverse (D p q) else 0

omit [Fintype ι] in
/-- The comparison map preserves degrees. -/
private theorem cancelPairInclusion_degree (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
    (ha : IsUnit (D p q)) (j : {j // j ≠ p ∧ j ≠ q}) (k : ι)
    (h : cancelPairInclusion D p q j k ≠ 0) : e k = e j := by
  by_cases hjk : (j : ι) = k
  · rw [hjk]
  · by_cases hk : k = p
    · subst hk
      have : Nontrivial R := nontrivial_of_ne _ _ h
      simp only [cancelPairInclusion, of_apply, hjk, ite_false, ite_true, zero_sub,
        neg_ne_zero] at h
      exact add_right_cancel ((hD k q ha.ne_zero).symm.trans (hD j q (left_ne_zero_of_mul h)))
    · simp [cancelPairInclusion, hjk, hk] at h

/-- The comparison map is a chain map: `cancelPair D p q * Φ = Φ * D`. -/
private theorem cancelPair_mul_cancelPairInclusion (hDD : D * D = 0) (ha : IsUnit (D p q)) :
    D.cancelPair p q * cancelPairInclusion D p q = cancelPairInclusion D p q * D := by
  ext j k
  have hD (x y : ι) : ∑ m, D x m * D m y = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hDD x) y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [cancelPair_apply, cancelPairInclusion, of_apply]
  set u := Ring.inverse (D p q)
  have hu : D p q * u = 1 := Ring.mul_inverse_cancel _ ha
  have hu' : u * D p q = 1 := Ring.inverse_mul_cancel _ ha
  -- Each term on the left is a function of the generator `m`, which vanishes at `p` and at `q`.
  rw [Matrix.sum_subtype_ne_ne
    (F := fun m ↦ (D j m - D j q * u * D p m) *
      ((if m = k then 1 else 0) - if k = p then D m q * u else 0))
    (by
      by_cases hk : k = p
      · subst hk; simp [hu]
      · simp [hk, Ne.symm hk])
    (by rw [mul_assoc (D j q), hu', mul_one, sub_self, zero_mul])]
  -- The column `q` of `D * D` vanishes, so the correction by `D m q a⁻¹` contributes nothing.
  have hq : ∑ m, (D j m - D j q * u * D p m) * (if k = p then D m q * u else 0) = 0 := by
    split_ifs
    · rw [Finset.sum_congr rfl fun m _ ↦ (show (D j m - D j q * u * D p m) * (D m q * u) =
          D j m * D m q * u - D j q * u * (D p m * D m q) * u by ring),
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hD, hD]
      ring
    · simp
  rw [Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib, hq, sub_zero]
  conv_rhs => rw [Finset.sum_congr rfl fun m _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Enumerating the generators of each degree in another order multiplies the componentwise torsion
by an element whose square is `1`. -/
private theorem exists_componentwiseParityTorsion_reindex
    {C : HomologicalComplex (ModuleCat R) (ComplexShape.up (ZMod 2))} {κ : ZMod 2 → Type*}
    {n : ZMod 2 → ℕ} (b : ∀ k, Basis (κ k) R (C.X k)) (σ σ' : ∀ k, κ k ≃ Fin (n k)) {Q : Type*}
    [CommRing Q] [IsArtinianRing Q] [IsReduced Q] (f : R →+* Q) :
    ∃ s : Q, s * s = 1 ∧ C.componentwiseParityTorsion (fun k ↦ (b k).reindex (σ k)) f =
      C.componentwiseParityTorsion (fun k ↦ (b k).reindex (σ' k)) f * s := by
  have h : (fun k ↦ (b k).reindex (σ k)) =
      fun k ↦ ((b k).reindex (σ' k)).reindex ((σ' k).symm.trans (σ k)) :=
    funext fun k ↦ Basis.eq_of_apply_eq fun i ↦ by simp
  refine ⟨(((Equiv.Perm.sign ((σ' 0).symm.trans (σ 0)) *
    Equiv.Perm.sign ((σ' 1).symm.trans (σ 1)) : ℤˣ) : ℤ) : Q), ?_, ?_⟩
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · rw [h]
    exact HomologicalComplex.componentwiseParityTorsion_reindex fun k ↦ (σ' k).symm.trans (σ k)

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

variable (hD hDD) in
/-- The comparison chain map from the complex of the Schur complement to the complex of `D`,
sending each remaining generator `j` to `j - D j q a⁻¹ p`. -/
private def cancelPairHom (ha : IsUnit (D p q)) :
    gradedMatrixComplex (e ∘ Subtype.val) (D.cancelPair p q)
        (gradedMatrix_degree_cancelPair hD) (cancelPair_mul_self hDD ha) ⟶
      gradedMatrixComplex e D hD hDD :=
  gradedMatrixComplexHom (cancelPairInclusion D p q) (cancelPairInclusion_degree hD ha)
    (cancelPair_mul_cancelPairInclusion hDD ha)

/-- The comparison map sends a remaining generator `j` to `j` minus a multiple of `p`. -/
private theorem cancelPairHom_f_basis (ha : IsUnit (D p q)) (k : ZMod 2)
    (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}) :
    ((cancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
        gradedMatrixComplexBasis e D hD hDD k ⟨j.val, j.property⟩ =
      -∑ m : {m // e m = k}, (if (m : ι) = p then D j q * Ring.inverse (D p q) else 0) •
        gradedMatrixComplexBasis e D hD hDD k m := by
  rw [cancelPairHom, gradedMatrixComplexHom_f_basis]
  simp only [cancelPairInclusion, of_apply, sub_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (⟨j.val, j.property⟩ : {m // e m = k}) (fun m _ hm ↦ by
    rw [ite_eq_right fun h ↦ hm (Subtype.ext h.symm), zero_smul]) (by simp)]
  simp

/-- In the degree of `p`, the comparison map sends a remaining generator `j` to `j` up to a
multiple of `p`. -/
private theorem cancelPairHom_f_basis_sub_mem (ha : IsUnit (D p q)) (hpq : e q = e p + 1)
    {k : ZMod 2} (hk : e p = k) (j : {j : {j // j ≠ p ∧ j ≠ q} // e j = k}) :
    ((cancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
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
    ((cancelPairHom hD hDD ha).f k).hom (gradedMatrixComplexBasis _ _ _ _ k j) -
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
  rw [hp, hq, ← LinearMap.toMatrix_apply, toMatrix_gradedMatrixComplex_d]
  rfl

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
  obtain ⟨s, hs, hsC⟩ := exists_componentwiseParityTorsion_reindex _ σ (pivotEnum hpq) f
  obtain ⟨s', hs', hsS⟩ := exists_componentwiseParityTorsion_reindex _
    (fun k ↦ Fintype.equivFin {i // (e ∘ Subtype.val) i = k}) τ f
  refine ⟨ε * s * s', ?_, ?_⟩
  · rw [show ε * s * s' * (ε * s * s') = ε * ε * (s * s) * (s' * s') by ring, hε, hs, hs',
      one_mul, one_mul]
  · rw [hsC, h, hsS]
    ring

omit [DecidableEq ι] in
/-- The hypotheses of the cancellation theorems for based two-periodic complexes, in the bases
enumerated with the pivots first: the comparison map sends each remaining generator to itself up to
a multiple of `p` in the degree `k` of `p`, and exactly to itself in the degree `k'` of `q`, and the
coordinate along `q` of the differential of `p` is `D p q`. -/
private theorem cancelPairHom_hypotheses [DecidableEq ι] (ha : IsUnit (D p q))
    (hpq : e q = e p + 1) {k k' : ZMod 2} (hk : e p = k) (hk' : e q = k') :
    (∀ l, ((cancelPairHom hD hDD ha).f k).hom ((gradedMatrixComplexBasis (e ∘ Subtype.val)
        (D.cancelPair p q) (gradedMatrix_degree_cancelPair hD) (cancelPair_mul_self hDD ha)
          k).reindex (Fintype.equivFin _) l) -
        (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) l.succ ∈
      R ∙ (gradedMatrixComplexBasis e D hD hDD k).reindex (pivotEnum hpq k) 0) ∧
    (∀ l, ((cancelPairHom hD hDD ha).f k').hom ((gradedMatrixComplexBasis (e ∘ Subtype.val)
        (D.cancelPair p q) (gradedMatrix_degree_cancelPair hD) (cancelPair_mul_self hDD ha)
          k').reindex (Fintype.equivFin _) l) -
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
    (φ := cancelPairHom hD hDD ha) h₁ h₀ f (by rw [hrepr]; exact ha.map f)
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
    (φ := cancelPairHom hD hDD ha) h₀ h₁ f (by rw [hrepr]; exact ha.map f)
  rw [hrepr] at h
  exact ⟨ε, hε, h⟩

end Torsion

end TauCeti
