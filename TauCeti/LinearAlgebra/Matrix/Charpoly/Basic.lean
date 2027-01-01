/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Eval.Mem
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Evaluation of the characteristic matrix

`Matrix.map_eval_charmatrix` shows that evaluating the characteristic matrix entrywise at
`t` gives `Matrix.scalar n t - M`. This is used to extract the adjugate in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate`.

`Matrix.trace_eq_sum_of_charpoly_eq_prod`: if `charpoly M = ∏ t, (X - C (d t))`,
then `trace M = ∑ t, d t`, including for empty matrices.
`Matrix.trace_eq_sum_of_charpoly_eq_multiset_prod` is the same for the product of the `X - a` over
a multiset `s`, with trace the sum of `s`, and `Matrix.trace_eq_add_of_charpoly_eq_mul` is its case
`charpoly M = (X - C a) * (X - C b)`, with trace `a + b`.

`Matrix.map_charpoly_coeff`: a ring homomorphism, in bundled form or an algebra or bialgebra map,
sends the coefficients of the characteristic polynomial of a matrix to those of the image matrix.

`Matrix.charpoly_eq_of_isConj`: conjugate matrices have the same characteristic polynomial.
`Matrix.charpoly_eq_of_map_eq_conj`: two matrices whose images along an injective ring
homomorphism are conjugate have the same characteristic polynomial.

`Matrix.charmatrix_mul_charmatrix_eq_iff`: two products `(z I - S) (z I - T)` and
`(z I - S') (z I - T')` of monic linear matrix factors agree if and only if `S + T = S' + T'` and
`S * T = S' * T'`.

`Matrix.not_isUnit_charpoly`: the characteristic polynomial of a square matrix with nonempty
index type over a nontrivial commutative ring is not a unit.

`Matrix.natDegree_pos_and_lt_card_of_charpoly_eq_mul`: if the characteristic polynomial of an
`n × n` matrix over a domain is a product `A * B` of non-units, then `0 < deg A < n`.

`Matrix.eval_one_charpoly`: the characteristic polynomial of `M` takes the value `det (1 - M)` at
`1`. `Matrix.det_scalar_sub_mem_of_charpoly_coeff_mem` and
`Matrix.det_one_sub_mem_of_charpoly_coeff_mem`: if the coefficients of the characteristic polynomial
of `M` and `c` lie in a subsemiring `A`, then so does `det (c - M)`, in particular `det (1 - M)`.

`Matrix.coeff_charpoly_eq_zero_of_card_lt`: the coefficients of `det (X - A)` above the dimension
vanish.

`Matrix.semiconjBy_aeval_map_charpoly_units_conj`: polynomials indexed by the characteristic
polynomial, evaluated at a matrix read along a ring homomorphism, are compatible with conjugation
by units.
-/

public section

open Polynomial

/-- Evaluating each entry of the characteristic matrix at `t` gives `t • 1 - M`. -/
@[simp]
theorem Matrix.map_eval_charmatrix {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (t : R) :
    M.charmatrix.map (eval t) = Matrix.scalar n t - M := by
  simpa only [Matrix.matPolyEquiv_charmatrix, eval_sub, eval_X, eval_C] using
    (matPolyEquiv_eval_eq_map M.charmatrix t).symm

/-- A ring homomorphism sends the coefficients of the characteristic polynomial of a matrix to those
of the characteristic polynomial of the image matrix. -/
theorem Matrix.map_charpoly_coeff {R S F n : Type*} [CommRing R] [CommRing S] [Fintype n]
    [DecidableEq n] [FunLike F R S] [RingHomClass F R S] (f : F) (M : Matrix n n R) (k : ℕ) :
    f (M.charpoly.coeff k) = (M.map f).charpoly.coeff k := by
  rw [← RingHom.coe_coe f, charpoly_map, coeff_map]

/-- Conjugate square matrices have the same characteristic polynomial. -/
theorem Matrix.charpoly_eq_of_isConj {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : IsConj A B) : B.charpoly = A.charpoly := by
  obtain ⟨c, hc⟩ := h
  rw [(Units.eq_mul_inv_iff_mul_eq c).2 hc.eq.symm, coe_units_inv, charpoly_units_conj]

/-- Two matrices whose images along an injective ring homomorphism `f` are conjugate by a unit
have the same characteristic polynomial; for instance two matrices over a domain that are
conjugate over its fraction field. -/
theorem Matrix.charpoly_eq_of_map_eq_conj {R K n : Type*} [CommRing R] [CommRing K] [Fintype n]
    [DecidableEq n] {f : R →+* K} (hf : Function.Injective f) {A B : Matrix n n R}
    {P : (Matrix n n K)ˣ} (h : A.map f = P * B.map f * P⁻¹) : A.charpoly = B.charpoly := by
  refine Polynomial.map_injective f hf ?_
  rw [← charpoly_map, ← charpoly_map, h, coe_units_inv, charpoly_units_conj]

/-- Two products of monic linear matrix factors agree if and only if the sums and the products
of their constant terms agree. -/
theorem Matrix.charmatrix_mul_charmatrix_eq_iff {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {S T S' T' : Matrix n n R} :
    charmatrix S * charmatrix T = charmatrix S' * charmatrix T' ↔
      S + T = S' + T' ∧ S * T = S' * T' := by
  rw [← matPolyEquiv.injective.eq_iff, map_mul, map_mul, matPolyEquiv_charmatrix,
    matPolyEquiv_charmatrix, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix,
    X_sub_C_mul_X_sub_C_eq_iff]

/-- The characteristic polynomial of a square matrix with nonempty index type over a nontrivial
commutative ring is not a unit. -/
theorem Matrix.not_isUnit_charpoly {R n : Type*} [CommRing R] [Nontrivial R] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix n n R) : ¬ IsUnit A.charpoly := by
  intro h
  have hdeg := congrArg natDegree (A.charpoly_monic.isUnit_iff.mp h)
  rw [charpoly_natDegree_eq_dim, natDegree_one] at hdeg
  exact Fintype.card_ne_zero hdeg

/-- If the characteristic polynomial of an `n × n` matrix over a domain is a product `A * B` of
non-units, then `0 < deg A < n`. -/
theorem Matrix.natDegree_pos_and_lt_card_of_charpoly_eq_mul {R n : Type*} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] {A B : R[X]} (hA : ¬ IsUnit A) (hB : ¬ IsUnit B)
    {M : Matrix n n R} (hM : M.charpoly = A * B) :
    0 < A.natDegree ∧ A.natDegree < Fintype.card n := by
  have h_monic : (A * B).Monic := hM ▸ M.charpoly_monic
  have hA' := natDegree_pos_of_not_isUnit_of_dvd_monic h_monic hA (dvd_mul_right A B)
  have hB' := natDegree_pos_of_not_isUnit_of_dvd_monic h_monic hB (dvd_mul_left B A)
  rw [← M.charpoly_natDegree_eq_dim, hM, natDegree_mul (left_ne_zero_of_mul h_monic.ne_zero)
    (right_ne_zero_of_mul h_monic.ne_zero)]
  exact ⟨hA', Nat.lt_add_of_pos_right hB'⟩

/-- The coefficients of `det (X - A)` above the dimension vanish. -/
theorem Matrix.coeff_charpoly_eq_zero_of_card_lt {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) {k : ℕ} (hk : Fintype.card ι < k) :
    A.charpoly.coeff k = 0 := by
  nontriviality R
  exact coeff_eq_zero_of_natDegree_lt ((Matrix.charpoly_natDegree_eq_dim A).trans_lt hk)

/-- If the characteristic polynomial of a square matrix is the product of the `X - a` over the
elements `a` of a multiset `s`, then its trace is the sum of `s`. -/
theorem Matrix.trace_eq_sum_of_charpoly_eq_multiset_prod {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι R} {s : Multiset R}
    (h : M.charpoly = (s.map fun a ↦ X - C a).prod) : M.trace = s.sum := by
  rw [trace_eq_neg_charpoly_nextCoeff, h, multiset_prod_X_sub_C_nextCoeff, neg_neg]

/-- If the characteristic polynomial of a square matrix is `∏_t (X - d t)`, then its trace is
`∑_t d t`. -/
theorem Matrix.trace_eq_sum_of_charpoly_eq_prod {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι R} {d : ι → R}
    (h : M.charpoly = ∏ t, (X - C (d t))) : M.trace = ∑ t, d t := by
  rw [Finset.sum_eq_multiset_sum]
  exact trace_eq_sum_of_charpoly_eq_multiset_prod (s := Finset.univ.val.map d)
    (by rw [h, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl)

/-- If the characteristic polynomial of a square matrix is `(X - a) (X - b)`, then its trace is
`a + b`. -/
theorem Matrix.trace_eq_add_of_charpoly_eq_mul {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι R} {a b : R} (h : M.charpoly = (X - C a) * (X - C b)) :
    M.trace = a + b := by
  simpa using trace_eq_sum_of_charpoly_eq_multiset_prod (s := {a, b}) (by simpa using h)

/-- **Polynomials indexed by the characteristic polynomial are compatible with conjugation.** For
a ring homomorphism `f : R →+* S` and polynomials `g P` over `S` indexed by polynomials `P` over
`R`, the image of a unit `z` intertwines `g P (y)` with `g P (z y z⁻¹)`, read along `f`, where `P`
is the characteristic polynomial of `y` (and of `z y z⁻¹`). -/
theorem Matrix.semiconjBy_aeval_map_charpoly_units_conj {R S n : Type*} [CommRing R] [CommRing S]
    [Fintype n] [DecidableEq n] (f : R →+* S) (g : R[X] → S[X]) (z : (Matrix n n R)ˣ)
    (y : Matrix n n R) :
    SemiconjBy ((z : Matrix n n R).map f) (aeval (y.map f) (g y.charpoly))
      (aeval (((z : Matrix n n R) * y * (z⁻¹ : (Matrix n n R)ˣ)).map f)
        (g ((z : Matrix n n R) * y * (z⁻¹ : (Matrix n n R)ˣ)).charpoly)) := by
  rw [coe_units_inv, charpoly_units_conj, SemiconjBy]
  refine (aeval_mul_eq_mul_aeval ?_ _).symm
  simp [← Matrix.map_mul, Matrix.mul_assoc]

namespace Matrix

/-- The characteristic polynomial of an invertible matrix has nonzero constant term. -/
theorem not_X_dvd_charpoly_of_isUnit {K n : Type*} [CommRing K] [Nontrivial K]
    [Fintype n] [DecidableEq n]
    {B : Matrix n n K} (hB : IsUnit B) :
    ¬ (X : K[X]) ∣ B.charpoly := by
  rw [X_dvd_iff]; intro h0
  have hdet := Matrix.det_eq_sign_charpoly_coeff B
  rw [h0, mul_zero] at hdet
  exact ((isUnit_iff_isUnit_det B).mp hB).ne_zero hdet

/-- Over a field, `B` is invertible iff `X` does not divide `B.charpoly`. -/
theorem isUnit_iff_not_X_dvd_charpoly {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (B : Matrix n n K) : IsUnit B ↔ ¬ (X : K[X]) ∣ B.charpoly := by
  refine ⟨not_X_dvd_charpoly_of_isUnit, fun h ↦ ?_⟩
  rw [isUnit_iff_isUnit_det, det_eq_sign_charpoly_coeff]
  rw [X_dvd_iff] at h
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).isUnit

end Matrix

/-- Conjugating a matrix conjugates its characteristic matrix by the same constant matrices. -/
theorem Matrix.charmatrix_units_conj {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (G : (Matrix n n R)ˣ) (M : Matrix n n R) :
    ((G : Matrix n n R) * M * (↑G⁻¹ : Matrix n n R)).charmatrix =
      (G : Matrix n n R).map C * M.charmatrix * (↑G⁻¹ : Matrix n n R).map C := by
  have h : (G : Matrix n n R) * M * (↑G⁻¹ : Matrix n n R) * G = G * M := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [← charmatrix_mul_map_C_of_mul_eq_mul h, mul_assoc _ ((G : Matrix n n R).map C),
    Matrix.coe_units_inv, Matrix.GeneralLinearGroup.coe_map_mul_map_inv, mul_one]

section EvalCharpoly

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of `M` takes the value `det (1 - M)` at `1`. -/
@[simp]
theorem Matrix.eval_one_charpoly (M : Matrix n n R) : M.charpoly.eval 1 = (1 - M).det := by
  rw [Matrix.eval_charpoly, map_one]

/-- If every coefficient of the characteristic polynomial of a matrix `M` and the scalar `c` lie in
a subsemiring `A`, then `det (c - M)` lies in `A`. -/
theorem Matrix.det_scalar_sub_mem_of_charpoly_coeff_mem {S : Type*} [SetLike S R]
    [SubsemiringClass S R] {A : S} {M : Matrix n n R} {c : R} (hc : c ∈ A)
    (hM : ∀ i : ℕ, M.charpoly.coeff i ∈ A) : (Matrix.scalar n c - M).det ∈ A := by
  rw [← Matrix.eval_charpoly]
  exact eval_mem (fun i _ ↦ hM i) hc

/-- If every coefficient of the characteristic polynomial of a matrix `M` lies in a subsemiring `A`,
then `(1 - M).det` lies in `A`.

Adapted from `New.Selmer.exists_det_one_sub_ne_zero` in
`grh/src/New/Congruences/FirstOrder/DenominatorBound.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem Matrix.det_one_sub_mem_of_charpoly_coeff_mem {S : Type*} [SetLike S R]
    [SubsemiringClass S R] {A : S} {M : Matrix n n R} (hM : ∀ i : ℕ, M.charpoly.coeff i ∈ A) :
    (1 - M).det ∈ A := by
  simpa only [map_one] using Matrix.det_scalar_sub_mem_of_charpoly_coeff_mem (one_mem A) hM

end EvalCharpoly
