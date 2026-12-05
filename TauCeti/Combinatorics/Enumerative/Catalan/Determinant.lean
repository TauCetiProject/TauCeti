/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Catalan
import TauCeti.LinearAlgebra.Matrix.Determinant.LinearFactors

/-!
# The Gessel–Viennot determinant of Catalan numbers

For `α : Fin n → ℕ`, `TauCeti.det_catalan_add` evaluates the determinant of the matrix of
Catalan numbers `C_(α i + j)`, `i, j < n`, over a field `K` of characteristic zero:

  `det (C_(α i + j))`
    `= ∏_{i < j} (α j - α i) · ∏_i (i + n)! (2 α i)! / ((2 i)! (α i)! (α i + n)!)`.

The right side vanishes exactly when two of the `α i` agree. For `α i = i + β` the matrix is the
Hankel matrix `(C_(i + j + β))` of the shifted Catalan numbers.

## Implementation notes

The proof is Krattenthaler's. The ratio recurrence `(m + 2) C_(m + 1) = 2 (2m + 1) C_m` gives

  `C_(α + j) (α + 1) ⋯ (α + n) = (2α choose α) · 4 ^ j · p_j (α)`,

with `p_j (X) = (X + j + 2) ⋯ (X + n) · (X + 1/2) ⋯ (X + j - 1/2)`. After taking these factors
out of the rows and columns, the determinant of `p_j (α i)` is evaluated by
`Matrix.det_prod_add_mul_prod_add`, and the remaining constants simplify to the factorials.

## References

* C. Krattenthaler, *Determinants of (generalised) Catalan numbers*, J. Statist. Plann.
  Inference 140 (2010), Theorem 3 and its proof; Krattenthaler attributes the formula to
  I. M. Gessel and X. Viennot.
-/

public section

open Finset Matrix

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

/-- From the ratio recurrence of the Catalan numbers: `C_(α + j) (α + 1) ⋯ (α + j + 1)` is
`(2α choose α) · 4 ^ j · (α + 1/2) ⋯ (α + j - 1/2)`. -/
private theorem catalan_add_mul_prod_range (α j : ℕ) :
    (catalan (α + j) : K) * ∏ m ∈ range (j + 1), ((α : K) + ((m : K) + 1)) =
      α.centralBinom * 4 ^ j * ∏ m ∈ range j, ((α : K) + ((m : K) + 1 / 2)) := by
  induction j with
  | zero =>
    rw [← succ_mul_catalan_eq_centralBinom]
    simp only [add_zero, zero_add, range_one, prod_singleton, pow_zero, mul_one,
      prod_range_zero]
    push_cast
    ring
  | succ j ih =>
    have h : ((α : K) + j + 2) * catalan (α + j + 1) =
        2 * (2 * (α + j) + 1) * catalan (α + j) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ (α + j)
    rw [prod_range_succ, prod_range_succ (fun m : ℕ => (α : K) + ((m : K) + 1 / 2)),
      ← add_assoc]
    push_cast
    linear_combination (∏ m ∈ range (j + 1), ((α : K) + ((m : K) + 1))) * h +
      2 * (2 * ((α : K) + j) + 1) * ih

/-- Row `i` of the Catalan matrix, multiplied by `(α + 1) ⋯ (α + n)`, factors as
`(2α choose α) · 4 ^ j · p_j (α)`. -/
private theorem prod_range_mul_catalan_add (α : ℕ) {n j : ℕ} (hj : j < n) :
    (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) * catalan (α + j) =
      α.centralBinom * (4 ^ j * ((∏ m ∈ Ico (j + 1) n, ((α : K) + ((m : K) + 1))) *
        ∏ m ∈ range j, ((α : K) + ((m : K) + 1 / 2)))) := by
  rw [← prod_range_mul_prod_Ico _ (show j + 1 ≤ n by omega)]
  linear_combination (∏ m ∈ Ico (j + 1) n, ((α : K) + ((m : K) + 1))) *
    catalan_add_mul_prod_range (K := K) α j

omit [CharZero K] in
/-- `(α + 1) ⋯ (α + n) · α! = (α + n)!`. -/
private theorem prod_range_mul_factorial (α n : ℕ) :
    (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) * α.factorial = (α + n).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
  push_cast
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun m _ => by ring

/-- `4 ^ n (n + 1/2) (n - 1/2) ⋯ (3/2) · n! = (2n + 1)!`. -/
private theorem four_pow_mul_prod_range_mul_factorial (n : ℕ) :
    4 ^ n * (∏ k ∈ range n, ((n : K) + 1 - ((k : K) + 1 / 2))) * n.factorial =
      (2 * n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ', prod_congr rfl fun k _ => show ((n + 1 : ℕ) : K) + 1 -
      (((k + 1 : ℕ) : K) + 1 / 2) = (n : K) + 1 - ((k : K) + 1 / 2) by push_cast; ring,
      show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    linear_combination (4 * ((n : K) + 3 / 2) * (n + 1)) * ih

/-- The constant of the Catalan determinant: `4 ^ (0 + 1 + ⋯ + (n - 1))` times
`∏_{k < m < n} (m - k + 1/2) · ∏_{i < n} (2i)!` is `∏_{i < n} (i + n)!`. -/
private theorem prod_four_pow_mul_prod_mul_prod_factorial (n : ℕ) :
    (∏ j ∈ range n, (4 : K) ^ j) *
        (∏ m ∈ range n, ∏ k ∈ range m, ((m : K) + 1 - ((k : K) + 1 / 2))) *
        ∏ i ∈ range n, ((2 * i).factorial : K) =
      ∏ i ∈ range n, ((i + n).factorial : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- `∏_{i ≤ n} (i + n + 1)! = (2n + 1)! · ∏_{i < n} (i + n + 1) · ∏_{i < n} (i + n)!`.
    have hasc : (∏ i ∈ range n, ((i + n + 1 : ℕ) : K)) * n.factorial = (2 * n).factorial := by
      rw [two_mul, ← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
      push_cast
      rw [mul_comm]
      congr 1
      exact prod_congr rfl fun m _ => by ring
    have hright : ∏ i ∈ range (n + 1), ((i + (n + 1)).factorial : K) =
        (2 * n + 1).factorial * ((∏ i ∈ range n, ((i + n + 1 : ℕ) : K)) *
          ∏ i ∈ range n, ((i + n).factorial : K)) := by
      rw [prod_range_succ, ← prod_mul_distrib, mul_comm, show n + (n + 1) = 2 * n + 1 by ring]
      congr 1
      exact prod_congr rfl fun i _ => by
        rw [show i + (n + 1) = i + n + 1 by ring, Nat.factorial_succ]
        push_cast
        ring
    rw [hright, ← ih, prod_range_succ, prod_range_succ, prod_range_succ]
    have hn := four_pow_mul_prod_range_mul_factorial (K := K) n
    have hpos : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    apply mul_right_cancel₀ hpos
    linear_combination ((∏ j ∈ range n, (4 : K) ^ j) *
        (∏ m ∈ range n, ∏ k ∈ range m, ((m : K) + 1 - ((k : K) + 1 / 2))) *
        ∏ i ∈ range n, ((2 * i).factorial : K)) *
      (((2 * n).factorial : K) * hn - ((2 * n + 1).factorial : K) * hasc)

/-- The factor of row `i` in the Catalan determinant, multiplied by `(α + 1) ⋯ (α + n)`:
`(α + 1) ⋯ (α + n) · (i + n)! (2α)! / ((2i)! α! (α + n)!)` is
`(2α choose α) · (i + n)! / (2i)!`. -/
private theorem prod_range_mul_factorial_div_factorial (α i n : ℕ) :
    (∏ m ∈ range n, ((α : K) + ((m : K) + 1))) *
        ((((i + n).factorial * (2 * α).factorial : ℕ) : K) /
          (((2 * i).factorial * α.factorial * (α + n).factorial : ℕ) : K)) =
      α.centralBinom * (((i + n).factorial : K) / ((2 * i).factorial : K)) := by
  have hfac (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hcb : (α.centralBinom : K) * α.factorial * α.factorial = (2 * α).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * α) (k := α) (by omega)
    rw [show 2 * α - α = α by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    rw [← h]
    push_cast
    ring
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (by push_cast; simp [hfac]) (hfac _)]
  push_cast
  linear_combination ((i + n).factorial : K) * ((2 * i).factorial : K) *
    ((-∏ m ∈ range n, ((α : K) + ((m : K) + 1))) * hcb +
      ((α.centralBinom : K) * α.factorial) * prod_range_mul_factorial (K := K) α n)

/-- The Catalan matrix with row `i` multiplied by `(α i + 1) ⋯ (α i + n)`: taking
`(2 α i choose α i)` out of row `i` and `4 ^ j` out of column `j` leaves the determinant of the
`p_j (α i)`, which `Matrix.det_prod_add_mul_prod_add` evaluates. -/
private theorem prod_mul_det_catalan_add {n : ℕ} (α : Fin n → ℕ) :
    (∏ i, ∏ m ∈ range n, ((α i : K) + ((m : K) + 1))) *
        (Matrix.of fun i j : Fin n => (catalan (α i + j) : K)).det =
      (∏ i, ((α i).centralBinom : K)) * ((∏ j : Fin n, (4 : K) ^ (j : ℕ)) *
        ((∏ i : Fin n, ∏ j ∈ Ioi i, ((α j : K) - α i)) *
          ∏ m ∈ range n, ∏ k ∈ range m, ((m : K) + 1 - ((k : K) + 1 / 2)))) := by
  have h1 := det_mul_column (fun i => ∏ m ∈ range n, ((α i : K) + ((m : K) + 1)))
    (Matrix.of fun i j : Fin n => (catalan (α i + j) : K))
  have h2 := det_mul_column (fun i => ((α i).centralBinom : K))
    (Matrix.of fun i j : Fin n => (4 : K) ^ (j : ℕ) *
      ((∏ m ∈ Ico ((j : ℕ) + 1) n, ((α i : K) + ((m : K) + 1))) *
        ∏ m ∈ range j, ((α i : K) + ((m : K) + 1 / 2))))
  have h3 := det_mul_row (fun j : Fin n => (4 : K) ^ (j : ℕ))
    (Matrix.of fun i j : Fin n =>
      (∏ m ∈ Ico ((j : ℕ) + 1) n, ((α i : K) + ((m : K) + 1))) *
        ∏ m ∈ range j, ((α i : K) + ((m : K) + 1 / 2)))
  simp only [of_apply] at h1 h2 h3
  rw [← h1, ← det_prod_add_mul_prod_add (fun i => (α i : K)) (fun m => (m : K) + 1)
    (fun m => (m : K) + 1 / 2), ← h3, ← h2]
  congr 1
  ext i j
  exact prod_range_mul_catalan_add (α i) j.isLt

/-- **The Gessel–Viennot Catalan determinant.** For `α : Fin n → ℕ`, the determinant of the
Catalan numbers `C_(α i + j)`, `i, j < n`, over a field of characteristic zero is
`∏_{i < j} (α j - α i) · ∏_i (i + n)! (2 α i)! / ((2 i)! (α i)! (α i + n)!)`. -/
theorem det_catalan_add {n : ℕ} (α : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n => (catalan (α i + j) : K)).det =
      (∏ i : Fin n, ∏ j ∈ Ioi i, ((α j : K) - α i)) *
        ∏ i : Fin n, ((((i : ℕ) + n).factorial * (2 * α i).factorial : ℕ) : K) /
          (((2 * (i : ℕ)).factorial * (α i).factorial * (α i + n).factorial : ℕ) : K) := by
  have hr0 : ∏ i, ∏ m ∈ range n, ((α i : K) + ((m : K) + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun m _ => by
      rw [show (α i : K) + ((m : K) + 1) = ((α i + m + 1 : ℕ) : K) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
  -- The constant: `∏_{i < n} (i + n)! / (2i)!` is
  -- `4 ^ (0 + ⋯ + (n - 1)) ∏_{k < m < n} (m - k + 1/2)`.
  have hG : ∏ i : Fin n, ((((i : ℕ) + n).factorial : K) / ((2 * (i : ℕ)).factorial : K)) =
      (∏ j : Fin n, (4 : K) ^ (j : ℕ)) *
        ∏ m ∈ range n, ∏ k ∈ range m, ((m : K) + 1 - ((k : K) + 1 / 2)) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => (((i + n).factorial : K) / ((2 * i).factorial : K))),
      Fin.prod_univ_eq_prod_range (fun j => (4 : K) ^ j), prod_div_distrib,
      ← prod_four_pow_mul_prod_mul_prod_factorial, mul_div_assoc,
      div_self (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      mul_one]
  have hprod := prod_congr (s₁ := univ) rfl fun i _ =>
    prod_range_mul_factorial_div_factorial (K := K) (α i) i n
  rw [prod_mul_distrib, prod_mul_distrib] at hprod
  apply mul_left_cancel₀ hr0
  rw [prod_mul_det_catalan_add]
  linear_combination (-(∏ i, ((α i).centralBinom : K)) *
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((α j : K) - α i)) * hG +
    (-∏ i : Fin n, ∏ j ∈ Ioi i, ((α j : K) - α i)) * hprod

end TauCeti
