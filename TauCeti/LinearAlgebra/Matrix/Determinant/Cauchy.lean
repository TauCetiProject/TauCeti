/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cauchy's determinant

For `a b : Fin n → K` over a field `K` with `a i + b j ≠ 0` for all `i` and `j`, the Cauchy
matrix `of fun i j ↦ (a i + b j)⁻¹` has the determinant
`(∏ i, ∏ j ∈ Ioi i, (a j - a i) * (b j - b i)) / ∏ i, ∏ j, (a i + b j)`.

## Main results

Each result below has the hypothesis `a i + b j ≠ 0` for all `i` and `j`.

* `Matrix.det_cauchy_succ`: the determinant of the Cauchy matrix of `a b : Fin (n + 1) → K` is
  `(a 0 + b 0)⁻¹ * (∏ i, (a i.succ - a 0) / (a i.succ + b 0)) *
  (∏ j, (b j.succ - b 0) / (a 0 + b j.succ))` times the determinant of the Cauchy matrix of
  `fun i ↦ a i.succ` and `fun j ↦ b j.succ`.
* `Matrix.det_cauchy`: Cauchy's determinant formula.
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
  let c : Fin (n + 1) → K := Fin.cons 0 fun i ↦ (a 0 + b 0) / (a i.succ + b 0)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun i j ↦ (a i + b j)⁻¹ - c i * (a 0 + b j)⁻¹
  have hB0 : ∀ j, B 0 j = (a 0 + b j)⁻¹ := fun j ↦ by
    simp only [B, c, of_apply, Fin.cons_zero, zero_mul, sub_zero]
  have hcol : ∀ i : Fin n, B i.succ 0 = 0 := fun i ↦ by
    simp only [B, c, of_apply, Fin.cons_succ]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ (h 0 0), one_div, sub_self]
  have hdet : (of fun i j ↦ (a i + b j)⁻¹).det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (Fin.cons_zero _ _) fun i j ↦ by
      rw [hB0]
      simp only [B, of_apply]
      ring
  have hsub : B.submatrix Fin.succ Fin.succ = of fun i j ↦
      (a i.succ - a 0) / (a i.succ + b 0) *
        ((b j.succ - b 0) / (a 0 + b j.succ) * (a i.succ + b j.succ)⁻¹) := by
    ext i j
    simp only [submatrix_apply, of_apply, B, c, Fin.cons_succ]
    field_simp [h i.succ j.succ, h i.succ 0, h 0 j.succ]
    ring
  have h1 := det_mul_column (fun i : Fin n ↦ (a i.succ - a 0) / (a i.succ + b 0))
    (of fun i j : Fin n ↦ (b j.succ - b 0) / (a 0 + b j.succ) * (a i.succ + b j.succ)⁻¹)
  have h2 := det_mul_row (fun j : Fin n ↦ (b j.succ - b 0) / (a 0 + b j.succ))
    (of fun i j : Fin n ↦ (a i.succ + b j.succ)⁻¹)
  simp only [of_apply] at h1 h2
  rw [hdet, det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, h1, h2]
  simp only [hcol, mul_zero, zero_mul, sum_const_zero, add_zero, hB0, Fin.val_zero, pow_zero,
    one_mul]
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

/-- If `a i + b j ≠ 0` for all `i` and `j`, then the determinant of the Cauchy matrix
`of fun i j ↦ (a i + b j)⁻¹` is not zero if and only if `a` and `b` are injective. -/
theorem det_cauchy_ne_zero_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {a b : ι → K}
    (h : ∀ i j, a i + b j ≠ 0) :
    (of fun i j ↦ (a i + b j)⁻¹).det ≠ 0 ↔ Function.Injective a ∧ Function.Injective b := by
  refine ⟨fun hdet ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · by_contra hne
    exact hdet (det_zero_of_row_eq hne (funext fun k ↦ by simp only [of_apply, hij]))
  · by_contra hne
    exact hdet (det_zero_of_column_eq hne fun k ↦ by simp only [of_apply, hij])
  let e := (Fintype.equivFin ι).symm
  have hdet : ((of fun i j ↦ (a i + b j)⁻¹).submatrix e e).det = _ :=
    det_cauchy (fun i ↦ a (e i)) (fun j ↦ b (e j)) fun i j ↦ h _ _
  rw [← det_submatrix_equiv_self e, hdet]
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
  rw [← not_iff_not, ← Ne, det_cauchy_ne_zero_iff h]
  simp only [Function.Injective, not_exists, not_and, not_not, or_imp, forall_and]

/-- For injective `a` and `b` with `a i + b j ≠ 0` for all `i` and `j`, the determinant of the
Cauchy matrix `of fun i j ↦ (a i + b j)⁻¹` is not zero. -/
theorem det_cauchy_ne_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {a b : ι → K}
    (ha : Function.Injective a) (hb : Function.Injective b) (h : ∀ i j, a i + b j ≠ 0) :
    (of fun i j ↦ (a i + b j)⁻¹).det ≠ 0 :=
  (det_cauchy_ne_zero_iff h).2 ⟨ha, hb⟩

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
