/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Determinants of products of linear factors

For `x : Fin n → R` and `a b : ℕ → R` over a commutative ring, let the `j`-th column be the
values at the `x i` of the polynomial

  `p_j(X) = (X + a (j + 1)) ⋯ (X + a (n - 1)) · (X + b 0) ⋯ (X + b (j - 1))`,

of degree `n - 1`. Then `Matrix.det_prod_add_mul_prod_add` evaluates

  `det (p_j (x i)) = ∏_{i < j} (x j - x i) · ∏_{k < m < n} (a m - b k)`.

This is Lemma 3 of C. Krattenthaler, *Advanced determinant calculus*, where `a m` is written
`A_(m+1)` and `b k` is written `B_(k+2)`; there the factors of the right side are written
`X_i - X_j` and `B_i - A_j`, the negatives of ours, and as there are equally many of each the
signs cancel. It is also Lemma 1 of his *Determinants of (generalised) Catalan numbers*.
Determinants of Catalan numbers and of binomial coefficients reduce to it.

The case without `a`-factors, `Matrix.det_prod_add_eq_det_vandermonde`, says that the matrix of
values `(x i + b 0) ⋯ (x i + b (j - 1))` has the Vandermonde determinant.

## Implementation notes

The proof subtracts from each column the next one. Since `p_j - p_(j+1)` is `a (j + 1) - b j`
times a polynomial of the same shape for `n - 1` factors, repeating this reduces the columns to
the monic polynomials `(X + b 0) ⋯ (X + b (j - 1))` of degree `j`, whose matrix of values has
the Vandermonde determinant (`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`).
-/

public section

open Finset Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The case of no `a`-factors: the matrix whose `(i, j)` entry is the product of `x i + b m`
for `m < j` has the Vandermonde determinant, since its columns are the values of monic
polynomials of increasing degree. -/
theorem det_prod_add_eq_det_vandermonde {n : ℕ} (x : Fin n → R) (b : ℕ → R) :
    (of fun i j : Fin n => ∏ m ∈ range j, (x i + b m)).det = (vandermonde x).det := by
  nontriviality R
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j => ∏ m ∈ range j, (X + C (b m)))
    (fun j => by
      rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_add_C (b m)]
      simp)
    (fun j => monic_prod_of_monic _ _ fun m _ => monic_X_add_C (b m))]
  simp [eval_prod]

/-- The column relation behind the reduction: `p_j - p_(j+1)` is `a (j + 1) - b j` times the
polynomial of the same shape with one `a`-factor fewer and the `a`'s shifted. -/
private theorem prod_Ico_add_mul_prod_range_add {j M : ℕ} (hj : j < M) (y : R)
    (a b : ℕ → R) :
    (∏ m ∈ Ico (j + 1) (M + 1), (y + a m)) * ∏ m ∈ range j, (y + b m) =
      (a (j + 1) - b j) * ((∏ m ∈ Ico (j + 1) M, (y + a (m + 1))) *
          ∏ m ∈ range j, (y + b m)) +
        (∏ m ∈ Ico (j + 1 + 1) (M + 1), (y + a m)) * ∏ m ∈ range (j + 1), (y + b m) := by
  rw [prod_eq_prod_Ico_succ_bot (by omega), prod_Ico_add' (fun m => y + a m), prod_range_succ]
  ring

/-- The determinant of `p_j (x i)` when only the factors `X + a m` with `m < M` are kept. -/
private theorem det_prod_Ico_add_mul_prod_range_add {n : ℕ} (x : Fin n → R) (b : ℕ → R)
    (M : ℕ) (a : ℕ → R) (hM : M ≤ n) :
    (of fun i j : Fin n =>
        (∏ m ∈ Ico ((j : ℕ) + 1) M, (x i + a m)) * ∏ m ∈ range j, (x i + b m)).det =
      (vandermonde x).det * ∏ m ∈ range M, ∏ k ∈ range m, (a m - b k) := by
  induction M generalizing a with
  | zero => simpa using det_prod_add_eq_det_vandermonde x b
  | succ M ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    -- Subtract from each column `j < M` the next column, then take out the factors
    -- `a (j + 1) - b j`; what is left is the case `M` for the shifted `a`.
    let d : Fin (n + 1) → R := fun j => if (j : ℕ) < M then a (j + 1) - b j else 1
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := of fun i j =>
      (∏ m ∈ Ico ((j : ℕ) + 1) M, (x i + a (m + 1))) * ∏ m ∈ range j, (x i + b m)
    -- Mathlib's column operations subtract the previous column, so reverse the order of the
    -- rows and columns first.
    rw [← det_submatrix_equiv_self Fin.revPerm,
      det_eq_of_forall_col_eq_smul_add_pred (B := (of fun i j => d j * B i j).submatrix
        Fin.revPerm Fin.revPerm) (fun j => if (j.rev : ℕ) < M then 1 else 0) (fun i => ?_)
        (fun i j => ?_), det_submatrix_equiv_self, det_mul_row, ih _ (by omega)]
    · have hd : ∏ j, d j = ∏ j ∈ range M, (a (j + 1) - b j) := by
        rw [Fin.prod_univ_eq_prod_range (fun j => if j < M then a (j + 1) - b j else 1), prod_ite,
          prod_const_one, mul_one]
        congr 1
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [hd, prod_range_succ', prod_range_zero, mul_one]
      simp_rw [prod_range_succ (fun k => a (_ + 1) - b k), prod_mul_distrib]
      ring
    · -- Column `0` is the reversed column `n`, where no `a`-factor is left and `d = 1`.
      simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_zero, of_apply, Fin.val_last, d, B]
      rw [ite_eq_right (by omega), one_mul, Ico_eq_empty_of_le hM,
        Ico_eq_empty_of_le (M.le_succ.trans hM), prod_empty, prod_empty]
    · simp only [submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc, of_apply,
        Fin.val_castSucc, Fin.val_succ, d, B]
      split_ifs with hj
      · rw [one_mul]
        exact prod_Ico_add_mul_prod_range_add hj (x i.rev) a b
      · have hjM : M ≤ (j.rev : ℕ) := not_lt.mp hj
        rw [Ico_eq_empty_of_le (Nat.add_le_add_right hjM 1),
          Ico_eq_empty_of_le (hjM.trans (Nat.le_succ _))]
        simp

/-- **Krattenthaler's determinant lemma.** For `x : Fin n → R` and `a b : ℕ → R`, the matrix
whose `(i, j)` entry is the product of `x i + a m` for `j < m < n` and of `x i + b k` for `k < j`
has determinant `∏_{i < j} (x j - x i) · ∏_{k < m < n} (a m - b k)`. -/
theorem det_prod_add_mul_prod_add {n : ℕ} (x : Fin n → R) (a b : ℕ → R) :
    (of fun i j : Fin n =>
        (∏ m ∈ Ico ((j : ℕ) + 1) n, (x i + a m)) * ∏ m ∈ range j, (x i + b m)).det =
      (∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i)) *
        ∏ m ∈ range n, ∏ k ∈ range m, (a m - b k) := by
  rw [det_prod_Ico_add_mul_prod_range_add x b n a le_rfl, det_vandermonde]

end Matrix
