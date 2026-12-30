/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.GaussianElimination

/-!
# Cauchy's determinant

For `a b : Fin n → K` over a field `K` with `a i + b j ≠ 0` for all `i` and `j`, the Cauchy
matrix `of fun i j ↦ (a i + b j)⁻¹` has the determinant
`(∏ i, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) / ∏ i, ∏ j, (a i + b j)`.

## Main results

The results on `(a i + b j)⁻¹` have the hypothesis `a i + b j ≠ 0` for all `i` and `j`.

* `Matrix.det_cauchy_succ`: the determinant of the Cauchy matrix of `a b : Fin (n + 1) → K` is
  `(a 0 + b 0)⁻¹ * (∏ i, (a i.succ - a 0) / (a i.succ + b 0)) *
  (∏ j, (b j.succ - b 0) / (a 0 + b j.succ))` times the determinant of the Cauchy matrix of
  `fun i ↦ a i.succ` and `fun j ↦ b j.succ`.
* `Matrix.det_cauchy`: Cauchy's determinant formula.
* `Matrix.det_cons_one_cauchy`: the determinant of the Cauchy matrix with one more row than columns,
  bordered by a column of ones.
* `Matrix.det_prod_erase_one_sub_mul`: Cauchy's determinant without denominators, over a
  commutative ring: the determinant of `of fun i k ↦ ∏ j ≠ k, (1 - x i * y j)` is
  `∏ i < j, (x j - x i) * (y j - y i)`.
* `Matrix.det_cauchy_ne_zero_iff`: over any finite index type, the determinant is not zero if and
  only if `a` and `b` are injective.
* `Matrix.det_cauchy_eq_zero_iff`: over any finite index type, the determinant is zero if and only
  if `a i = a j` or `b i = b j` for two distinct indices `i` and `j`.

The two vanishing criteria follow the model of `Matrix.det_vandermonde_ne_zero_iff` and
`Matrix.det_vandermonde_eq_zero_iff` in Mathlib.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, (5.9), p. 346.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, E.2 b], p. 177.
-/

public section

open Finset

namespace Matrix

/-- The determinant of the Cauchy matrix of `a b : Fin (n + 1) → K` is
`(a 0 + b 0)⁻¹ * (∏ i, (a i.succ - a 0) / (a i.succ + b 0)) *
(∏ j, (b j.succ - b 0) / (a 0 + b j.succ))` times the determinant of the Cauchy matrix of
`fun i ↦ a i.succ` and `fun j ↦ b j.succ`. This needs `a i + b j ≠ 0` for all `i` and `j`. -/
theorem det_cauchy_succ {K : Type*} [Field K] {n : ℕ} (a b : Fin (n + 1) → K)
    (h : ∀ i j, a i + b j ≠ 0) :
    (of fun i j ↦ (a i + b j)⁻¹).det =
      (a 0 + b 0)⁻¹ * (∏ i : Fin n, (a i.succ - a 0) / (a i.succ + b 0)) *
        (∏ j : Fin n, (b j.succ - b 0) / (a 0 + b j.succ)) *
          (of fun i j : Fin n ↦ (a i.succ + b j.succ)⁻¹).det := by
  rw [← det_gaussStep (of fun i j ↦ (a i + b j)⁻¹) (k := 0) fun j hj ↦ by simp at hj]
  set B := gaussStep (of fun i j ↦ (a i + b j)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0
    with hB
  have hB0 : B 0 0 = (a 0 + b 0)⁻¹ := by
    rw [hB, gaussStep_apply_of_le _ le_rfl, of_apply]
  have hcol : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by
    rw [hB, gaussStep_apply_of_lt_of_le _ i.succ_pos le_rfl]
    simp only [of_apply]
    rw [div_mul_cancel₀ _ (inv_ne_zero (h 0 0)), sub_self]
  have hsub : B.submatrix Fin.succ Fin.succ = of fun i j ↦
      (a i.succ - a 0) / (a i.succ + b 0) *
        ((b j.succ - b 0) / (a 0 + b j.succ) * (a i.succ + b j.succ)⁻¹) := by
    ext i j
    rw [submatrix_apply, hB, gaussStep_apply_of_lt_of_le _ i.succ_pos (Fin.zero_le _)]
    simp only [of_apply]
    field_simp [h i.succ j.succ, h i.succ 0, h 0 j.succ, h 0 0]
    ring
  have h1 := det_mul_column (fun i : Fin n ↦ (a i.succ - a 0) / (a i.succ + b 0))
    (of fun i j : Fin n ↦ (b j.succ - b 0) / (a 0 + b j.succ) * (a i.succ + b j.succ)⁻¹)
  have h2 := det_mul_row (fun j : Fin n ↦ (b j.succ - b 0) / (a 0 + b j.succ))
    (of fun i j : Fin n ↦ (a i.succ + b j.succ)⁻¹)
  simp only [of_apply] at h1 h2
  rw [det_succ_eq_mul_det_submatrix_of_column_zero B hcol, hB0, hsub, h1, h2]
  ring

/-- **Cauchy's determinant**: over a field, if `a i + b j ≠ 0` for all `i` and `j`, then the
determinant of `of fun i j ↦ (a i + b j)⁻¹` is
`(∏ i, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) / ∏ i, ∏ j, (a i + b j)`. -/
theorem det_cauchy {K : Type*} [Field K] {n : ℕ} (a b : Fin n → K)
    (h : ∀ i j, a i + b j ≠ 0) :
    (Matrix.of fun i j ↦ (a i + b j)⁻¹).det =
      (∏ i, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) / ∏ i, ∏ j, (a i + b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_cauchy_succ a b h, ih (fun i ↦ a i.succ) (fun j ↦ b j.succ) fun i j ↦ h _ _]
    simp only [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, prod_mul_distrib,
      prod_inv_distrib, div_eq_mul_inv, mul_inv]
    ring

/-- **The Cauchy determinant bordered by a column of ones**: over a field, if `a i + b j ≠ 0` for
all `i` and `j`, then the determinant of the matrix with a first column of ones and the entries
`(a i + b j)⁻¹` in row `j` and column `i + 1` is
`(-1) ^ n * (∏ i, ∏ j ∈ Ioi i, (a j - a i)) * (∏ i, ∏ j ∈ Ioi i, (b j - b i)) /
∏ i, ∏ j, (a i + b j)`. -/
theorem det_cons_one_cauchy {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) (b : Fin (n + 1) → K)
    (h : ∀ i j, a i + b j ≠ 0) :
    (of fun j ↦ (Fin.cons 1 fun i ↦ (a i + b j)⁻¹ : Fin (n + 1) → K)).det =
      (-1) ^ n * (∏ i, ∏ j ∈ Ioi i, (a j - a i)) * (∏ i, ∏ j ∈ Ioi i, (b j - b i)) /
        ∏ i, ∏ j, (a i + b j) := by
  -- Subtract the first row from the others; what remains below it is a scaled Cauchy matrix.
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    of (Fin.cons (Fin.cons 1 fun i ↦ (a i + b 0)⁻¹) fun j ↦
      Fin.cons 0 fun i ↦ (b 0 - b j.succ) * ((a i + b 0)⁻¹ * (a i + b j.succ)⁻¹)) with hB
  have hrow : (of fun j ↦ (Fin.cons 1 fun i ↦ (a i + b j)⁻¹ : Fin (n + 1) → K)).det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ ↦ 1) 0 (Fin.cons_zero _ _)
      (Fin.cases (fun i ↦ by simp [hB]) fun j ↦ Fin.cases (by simp [hB]) fun i ↦ ?_)
    have h₁ := h i 0
    have h₂ := h i j.succ
    simp only [hB, of_apply, Fin.cons_succ, Fin.cons_zero, one_mul]
    field_simp
    ring
  have hsub : B.submatrix Fin.succ Fin.succ =
      (of fun i j : Fin n ↦ (a i + b 0)⁻¹ * ((b 0 - b j.succ) * (a i + b j.succ)⁻¹))ᵀ := by
    ext j i
    simp only [hB, submatrix_apply, transpose_apply, of_apply, Fin.cons_succ]
    ring
  have h1 := det_mul_column (fun i : Fin n ↦ (a i + b 0)⁻¹)
    (of fun i j : Fin n ↦ (b 0 - b j.succ) * (a i + b j.succ)⁻¹)
  have h2 := det_mul_row (fun j : Fin n ↦ b 0 - b j.succ)
    (of fun i j : Fin n ↦ (a i + b j.succ)⁻¹)
  simp only [of_apply] at h1 h2
  have hneg : ∏ j : Fin n, (b 0 - b j.succ) = (-1) ^ n * ∏ j : Fin n, (b j.succ - b 0) := by
    simpa using Finset.prod_neg (s := univ) fun j : Fin n ↦ b j.succ - b 0
  rw [hrow, det_succ_eq_mul_det_submatrix_of_column_zero B fun j ↦ by simp [hB], hsub,
    det_transpose, h1, h2, det_cauchy a (fun j ↦ b j.succ) fun i j ↦ h i j.succ, hneg]
  simp only [hB, of_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ,
    prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv, mul_inv]
  ring

/-- The generic case of `Matrix.det_prod_erase_one_sub_mul`, where Cauchy's formula applies to the
families `(x i)⁻¹` and `-y j`. -/
private theorem det_prod_erase_one_sub_mul_of_ne_zero {K : Type*} [Field K] {n : ℕ}
    {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0) :
    (of fun i k ↦ ∏ j ∈ univ.erase k, (1 - x i * y j)).det =
      ∏ i, ∏ j ∈ Ioi i, (x j - x i) * (y j - y i) := by
  have hadd (i j) : (x i)⁻¹ + -y j = (x i)⁻¹ * (1 - x i * y j) := by
    field_simp [hx i]
    ring
  have hM : (of fun i k ↦ ∏ j ∈ univ.erase k, (1 - x i * y j)) =
      of fun i k ↦ ((x i)⁻¹ * ∏ j, (1 - x i * y j)) *
        (of fun i j ↦ ((x i)⁻¹ + -y j)⁻¹) i k := by
    ext i k
    rw [of_apply, of_apply, of_apply, hadd, ← mul_prod_erase univ _ (mem_univ k)]
    field_simp [hx i, hxy i k]
  -- each `x i` occurs in `n - 1` of the pairs `i < j`
  have hnum : ∏ i, ∏ j ∈ Ioi i, ((x j)⁻¹ - (x i)⁻¹) * (-y j - -y i) =
      (∏ i, (x i)⁻¹ ^ (n - 1)) * ∏ i, ∏ j ∈ Ioi i, (x j - x i) * (y j - y i) := by
    have h : ∏ i, ∏ j ∈ Ioi i, (x j)⁻¹ * (x i)⁻¹ = ∏ i, (x i)⁻¹ ^ (n - 1) := by
      rw [prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j _ ↦ (x j)⁻¹), prod_comm' (t' := univ)
        (s' := fun j ↦ {j}ᶜ) (by simp [eq_comm])]
      simp [card_compl]
    rw [← h, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    field_simp [hx i, hx j]
    ring
  have hden : ∏ i, ∏ j, ((x i)⁻¹ + -y j) =
      (∏ i, (x i)⁻¹) * (∏ i, (x i)⁻¹ ^ (n - 1)) * ∏ i, ∏ j, (1 - x i * y j) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [hadd, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [← pow_succ', Nat.sub_add_cancel i.pos]
  have hx₁ : ∏ i, (x i)⁻¹ ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (hx i)
  have hx₂ : ∏ i, (x i)⁻¹ ^ (n - 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (inv_ne_zero (hx i))
  have hxy' : ∏ i, ∏ j, (1 - x i * y j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun j _ ↦ hxy i j
  rw [hM, det_mul_column, det_cauchy _ _ fun i j ↦ by
    rw [hadd]; exact mul_ne_zero (inv_ne_zero (hx i)) (hxy i j), hnum, hden, prod_mul_distrib,
    mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero hx₁ hx₂) hxy')]
  ring

/-- **Cauchy's determinant without denominators**: over a commutative ring, the determinant of
`of fun i k ↦ ∏ j ≠ k, (1 - x i * y j)` is `∏ i < j, (x j - x i) * (y j - y i)`. When every
`1 - x i * y j` is invertible, this is Cauchy's determinant of the matrix `(1 - x i * y j)⁻¹`, with
the `i`-th row multiplied by `∏ j, (1 - x i * y j)`. -/
theorem det_prod_erase_one_sub_mul {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) :
    (of fun i k ↦ ∏ j ∈ univ.erase k, (1 - x i * y j)).det =
      ∏ i, ∏ j ∈ Ioi i, (x j - x i) * (y j - y i) := by
  -- it is enough to prove the formula for indeterminates, in the field of rational functions
  let P := MvPolynomial (Fin n ⊕ Fin n) ℤ
  have hinj := IsFractionRing.injective P (FractionRing P)
  have key : (of fun i k ↦ ∏ j ∈ univ.erase k,
      (1 - MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j) : P)).det =
      ∏ i, ∏ j ∈ Ioi i, ((MvPolynomial.X (.inl j) - MvPolynomial.X (.inl i)) *
        (MvPolynomial.X (.inr j) - MvPolynomial.X (.inr i)) : P) := by
    have hxy (i j : Fin n) : (1 - MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j) : P) ≠ 0 :=
      fun h ↦ by simpa using congrArg MvPolynomial.constantCoeff h
    have h := det_prod_erase_one_sub_mul_of_ne_zero
      (x := fun i : Fin n ↦ algebraMap P (FractionRing P) (MvPolynomial.X (.inl i)))
      (y := fun i : Fin n ↦ algebraMap P (FractionRing P) (MvPolynomial.X (.inr i)))
      (fun i ↦ (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero _))
      fun i j ↦ by simpa using (map_ne_zero_iff _ hinj).2 (hxy i j)
    apply hinj
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [map_prod, map_mul, map_sub]
    rw [← h]
    congr 1
    ext i k
    simp
  have h := congrArg (MvPolynomial.aeval (Sum.elim x y)) key
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply] at h
  simp only [map_prod, map_mul, map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  rw [← h]
  congr 1
  ext i k
  simp

/-- If `a i + b j ≠ 0` for all `i` and `j`, then the determinant of the Cauchy matrix
`of fun i j ↦ (a i + b j)⁻¹` is not zero if and only if `a` and `b` are injective. -/
theorem det_cauchy_ne_zero_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {a b : ι → K}
    (h : ∀ i j, a i + b j ≠ 0) :
    (of fun i j ↦ (a i + b j)⁻¹).det ≠ 0 ↔ Function.Injective a ∧ Function.Injective b := by
  refine ⟨fun hdet ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · by_contra ha
    exact hdet (det_of_comp_eq_zero_of_not_injective (fun x j ↦ (x + b j)⁻¹) ha)
  · by_contra hb
    rw [← det_transpose] at hdet
    exact hdet (det_of_comp_eq_zero_of_not_injective (fun y i ↦ (a i + y)⁻¹) hb)
  let e := (Fintype.equivFin ι).symm
  have hsub : (of fun i j ↦ (a i + b j)⁻¹).submatrix e e = of fun i j ↦ (a (e i) + b (e j))⁻¹ := by
    ext i j
    simp only [submatrix_apply, of_apply]
  rw [← det_submatrix_equiv_self e, hsub, det_cauchy _ _ fun i j ↦ h _ _]
  refine div_ne_zero (prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun j hj ↦ ?_)
    (prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun j _ ↦ h _ _)
  have hji : e j ≠ e i := e.injective.ne (mem_Ioi.1 hj).ne'
  exact mul_ne_zero (sub_ne_zero.2 (ha.ne hji)) (sub_ne_zero.2 (hb.ne hji))

/-- If `a i + b j ≠ 0` for all `i` and `j`, then the determinant of the Cauchy matrix
`of fun i j ↦ (a i + b j)⁻¹` is zero if and only if `a i = a j` or `b i = b j` for some
`i ≠ j`. -/
theorem det_cauchy_eq_zero_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {a b : ι → K}
    (h : ∀ i j, a i + b j ≠ 0) :
    (of fun i j ↦ (a i + b j)⁻¹).det = 0 ↔ ∃ i j, (a i = a j ∨ b i = b j) ∧ i ≠ j := by
  rw [← not_ne_iff, det_cauchy_ne_zero_iff h, not_and_or, Function.not_injective_iff,
    Function.not_injective_iff]
  simp only [or_and_right, exists_or]

/-- The Cauchy matrix of `a = (0, 1)` and `b = (1, 2)` has the determinant `1 / 12`. -/
example : (of fun i j : Fin 2 ↦ ((![0, 1] : Fin 2 → ℚ) i + ![1, 2] j)⁻¹).det = 1 / 12 := by
  rw [det_cauchy _ _ (by norm_num [Fin.forall_fin_two])]
  norm_num [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

/-- The `3 × 3` Hilbert matrix, the Cauchy matrix of `a = (0, 1, 2)` and `b = (1, 2, 3)`, has
the determinant `1 / 2160`. -/
example : (of fun i j : Fin 3 ↦ ((![0, 1, 2] : Fin 3 → ℚ) i + ![1, 2, 3] j)⁻¹).det = 1 / 2160 := by
  rw [det_cauchy _ _ (by norm_num [Fin.forall_fin_succ])]
  norm_num [Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.prod_Ioi_succ]

/-- For `a = (0, 1)` and `b = (0, -1)`, where `a 0 + b 0 = 0`, the matrix
`of fun i j ↦ (a i + b j)⁻¹` has the determinant `1`. -/
example : (of fun i j : Fin 2 ↦ ((![0, 1] : Fin 2 → ℚ) i + ![0, -1] j)⁻¹).det = 1 := by
  norm_num [det_fin_two]

end Matrix
