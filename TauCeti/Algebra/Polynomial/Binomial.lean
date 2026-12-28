/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Coefficients of powers of linear polynomials

The binomial coefficient formula for `(a + b X)^n` allows coefficient calculations without
expanding a polynomial into a finite sum at each use. Substituting `a + b X` into a polynomial
therefore re-expands its coefficients by the same binomial scalars. Read the other way, the
coefficients of `(X - z)^k Q` are polynomials of degree at most `k` in `z`
(`TauCeti.coeffXSubCPowMul`). At `a = 1` and `b = -1` the formula gives the coefficients
`(-1)^k C(n, k)` of `(1 - X)^n` (`TauCeti.coeff_one_sub_X_pow`).
-/

public section

namespace TauCeti

open Polynomial

/-- The coefficient of `X^k` in `(a + b X)^n`, including coefficients above the degree. -/
@[simp]
theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommSemiring R] (a b : R) (n k : ℕ) :
    ((C a + C b * X) ^ n).coeff k = (n.choose k : R) * a ^ (n - k) * b ^ k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  simp +contextual [mul_comm, mul_assoc, Nat.choose_eq_zero_of_lt]

/-- The coefficient of `X^k` in `(1 - X)^n` is `(-1)^k C(n, k)`. -/
theorem coeff_one_sub_X_pow {R : Type*} [Ring R] (n k : ℕ) :
    ((1 - X : R[X]) ^ n).coeff k = (-1) ^ k * n.choose k := by
  -- The formula holds over `ℤ` by the binomial formula, and `(1 - X)^n` is defined over `ℤ`.
  have hℤ : ((1 - X : ℤ[X]) ^ n).coeff k = (-1) ^ k * n.choose k := by
    rw [show (1 - X : ℤ[X]) = C 1 + C (-1) * X by simp [sub_eq_add_neg], coeff_C_add_C_mul_X_pow,
      one_pow, mul_one, mul_comm]
  have hmap : (1 - X : R[X]) ^ n = ((1 - X : ℤ[X]) ^ n).map (Int.castRingHom R) := by simp
  rw [hmap, coeff_map, hℤ]
  simp

/-! ### The coefficients of `(X - z)^k Q` as polynomials in `z` -/

section XSubCPowMul

variable {R : Type*} [CommRing R]

/-- The coefficient of `X^j` in `(X - z)^k Q`, as a polynomial in `z`:
`∑_{a + b = j} (k choose a) (-1)^(k - a) Q_b z^(k - a)`. It has degree at most `k`, and its
coefficient of `z^k` is the coefficient of `X^j` in `(-1)^k Q`. -/
noncomputable def coeffXSubCPowMul (k : ℕ) (Q : R[X]) (j : ℕ) : R[X] :=
  ∑ x ∈ Finset.antidiagonal j, C ((k.choose x.1 : R) * (-1) ^ (k - x.1) * Q.coeff x.2) *
    X ^ (k - x.1)

/-- Evaluating `TauCeti.coeffXSubCPowMul k Q j` at `z` gives the coefficient of `X^j` in
`(X - z)^k Q`. -/
@[simp]
theorem eval_coeffXSubCPowMul (k : ℕ) (Q : R[X]) (j : ℕ) (z : R) :
    (coeffXSubCPowMul k Q j).eval z = ((X - C z) ^ k * Q).coeff j := by
  rw [coeffXSubCPowMul, eval_finsetSum, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, eval_mul, eval_C, eval_pow, eval_X, neg_pow]
  ring

/-- The coefficients of `(X - z)^k Q` are polynomials of degree at most `k` in `z`. -/
theorem natDegree_coeffXSubCPowMul_le (k : ℕ) (Q : R[X]) (j : ℕ) :
    (coeffXSubCPowMul k Q j).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- The coefficient of `z^k` in the coefficient of `X^j` in `(X - z)^k Q` is the coefficient of
`X^j` in `(-1)^k Q`. -/
@[simp]
theorem coeff_coeffXSubCPowMul_self (k : ℕ) (Q : R[X]) (j : ℕ) :
    (coeffXSubCPowMul k Q j).coeff k = (-1) ^ k * Q.coeff j := by
  simp only [coeffXSubCPowMul, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ hmem hab
    rw [Finset.mem_antidiagonal] at hmem
    rcases le_or_gt a k with hak | hak
    · have ha : a ≠ 0 := fun ha => hab (by simp_all)
      simp [show k ≠ k - a by omega]
    · simp [Nat.choose_eq_zero_of_lt hak]
  · simp

end XSubCPowMul

end TauCeti

namespace Polynomial

/-- Substituting `a + b X` into a polynomial of degree below `N` re-expands its coefficients:
the coefficient of `X^j` is `∑_{k < N} P_k (k choose j) a^(k - j) b^j`. -/
theorem coeff_comp_C_add_C_mul_X {R : Type*} [CommSemiring R] (P : R[X]) {N : ℕ}
    (hP : P.natDegree < N) (a b : R) (j : ℕ) :
    (P.comp (C a + C b * X)).coeff j =
      ∑ k ∈ Finset.range N, P.coeff k * ((k.choose j : R) * a ^ (k - j) * b ^ j) := by
  conv_lhs => rw [P.as_sum_range' N hP]
  simp [sum_comp, TauCeti.coeff_C_add_C_mul_X_pow]

end Polynomial
