/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerPolynomials.Difference
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Alternating power sums, odd multiplication and the product formula for Euler polynomials

Three consequences of the difference equation `Eₙ(x + 1) + Eₙ(x) = 2xⁿ`:

* the alternating sums of `n`-th powers telescope to values of `Eₙ`,
  `2 ∑_{k ≤ m} (-1)^(m-k) kⁿ = Eₙ(m + 1) + (-1)^m Eₙ(0)`;
* for odd `m`, the multiplication theorem `Eₙ(mx) = mⁿ ∑_{k<m} (-1)^k Eₙ(x + k/m)`: after the
  substitution `x ↦ x/m` the alternating sum telescopes, so the right side solves the Euler
  difference equation, which determines `Eₙ` (`Polynomial.eq_euler_of_comp_X_add_one_add`);
* the product formula
  `∑_k (n choose k) Eₖ(h) Eₙ₋ₖ(x) = 2 (Eₙ₊₁(x + h) - (x + h - 1) Eₙ(x + h))` in every commutative
  `ℚ`-algebra. As polynomials in `x`, both sides solve `q(x + 1) + q(x) = 2 Eₙ(x + h)`: the left
  side by the translation formula, the right side by the difference equation at `n` and `n + 1`.
  Over a `ℚ`-algebra that equation has at most one polynomial solution.

The case of even `m` of the multiplication theorem involves the Bernoulli polynomials and is
`Polynomial.euler_comp_mul_of_even`.

## Main statements

* `Polynomial.two_mul_sum_range_neg_one_pow_mul_pow_eq_euler`: the alternating power sums
  (DLMF 24.4.8, there for `n ≥ 1`, with the sum from `k = 1`).
* `Polynomial.euler_comp_mul_of_odd`: for odd `m`,
  `Eₙ(mX) = mⁿ ∑_{k<m} (-1)^k Eₙ(X + k/m)` (DLMF 24.4.20).
* `Polynomial.sum_choose_mul_euler_mul_euler`: the product formula (DLMF 24.14.3).

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.4.8, p. 589, 24.4.20, p. 590, and 24.14.3,
  p. 595.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.3, p. 105.
-/

public section

open Finset

namespace Polynomial

/-- **Alternating power sums**: `2 ∑_{k ≤ m} (-1)^(m-k) kⁿ = Eₙ(m + 1) + (-1)^m Eₙ(0)`, with
`0⁰ = 1`. For `n ≥ 1` the term `k = 0` vanishes and this is DLMF 24.4.8. -/
theorem two_mul_sum_range_neg_one_pow_mul_pow_eq_euler (n m : ℕ) :
    2 * ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * (k : ℚ) ^ n =
      (euler n).eval ((m : ℚ) + 1) + (-1) ^ m * (euler n).eval 0 := by
  have hE (x : ℚ) : (euler n).eval (x + 1) + (euler n).eval x = 2 * x ^ n := by
    simpa using congrArg (eval x) (euler_comp_X_add_one_add n)
  induction m with
  | zero => simpa using (hE 0).symm
  | succ m ih =>
    have hsum : ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m + 1 - k) * (k : ℚ) ^ n =
        -∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * (k : ℚ) ^ n := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_succ]
      ring
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, hsum]
    push_cast
    linear_combination -ih - hE ((m : ℚ) + 1)

/-- **Multiplication theorem for an odd factor**: for odd `m`,
`Eₙ(mX) = mⁿ ∑_{k<m} (-1)^k Eₙ(X + k/m)` (DLMF 24.4.20). -/
theorem euler_comp_mul_of_odd (n : ℕ) {m : ℕ} (hm : Odd m) :
    (euler n).comp (C (m : ℚ) * X) =
      C ((m : ℚ) ^ n) * ∑ k ∈ range m, (-1) ^ k * (euler n).comp (X + C ((k : ℚ) / m)) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.pos.ne'
  set Y : ℚ[X] := C (m : ℚ)⁻¹ * X with hY
  have hYX : Y.comp (C (m : ℚ) * X) = X := by
    simp only [hY, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hm', C_1,
      one_mul]
  suffices h : (C ((m : ℚ) ^ n) *
      ∑ k ∈ range m, (-1) ^ k * (euler n).comp (X + C ((k : ℚ) / m))).comp Y = euler n by
    conv_lhs => rw [← h]
    rw [comp_assoc, hYX, comp_X]
  refine eq_euler_of_comp_X_add_one_add ?_
  -- `Eₙ((X + k)/m)` composed with `X + 1` is `Eₙ((X + k + 1)/m)`.
  have hshift (k : ℕ) : (euler n).comp (Y.comp (X + 1) + C ((k : ℚ) / m)) =
      (euler n).comp (Y + C (((k + 1 : ℕ) : ℚ) / m)) := by
    simp only [hY, mul_comp, C_comp, X_comp, Nat.cast_succ, div_eq_mul_inv, C_add, C_mul, C_1]
    congr 1
    ring
  -- For odd `m` the alternating sum telescopes to `Eₙ(Y + 1) + Eₙ(Y) = 2 Yⁿ`.
  have htel : ∑ k ∈ range m, (-1) ^ k * ((euler n).comp (Y + C (((k + 1 : ℕ) : ℚ) / m)) +
      (euler n).comp (Y + C ((k : ℚ) / m))) = 2 * Y ^ n := by
    have h := sum_range_sub' (fun k => (-1) ^ k * (euler n).comp (Y + C ((k : ℚ) / m))) m
    have hY1 := congrArg (·.comp Y) (euler_comp_X_add_one_add n)
    simp only [hm.neg_one_pow, pow_zero, one_mul, neg_one_mul, sub_neg_eq_add, Nat.cast_zero,
      zero_div, C_0, add_zero, div_self hm', C_1] at h
    simp only [add_comp, comp_assoc, X_comp, one_comp, mul_comp, pow_comp, ofNat_comp,
      Nat.cast_ofNat] at hY1
    rw [← hY1, add_comm ((euler n).comp (Y + 1)), ← h]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hc : C ((m : ℚ) ^ n) * C ((m : ℚ)⁻¹ ^ n) = 1 := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ hm', one_pow, C_1]
  simp only [mul_comp, C_comp, sum_comp, comp_assoc, add_comp, X_comp, pow_comp, neg_comp,
    one_comp, hshift, ← mul_add, ← sum_add_distrib]
  rw [htel, hY, mul_pow, ← C_pow]
  linear_combination 2 * X ^ n * hc

/-- **Product formula for the Euler polynomials**:
`∑_{k ≤ n} (n choose k) Eₖ(h) Eₙ₋ₖ(x) = 2 (Eₙ₊₁(x + h) - (x + h - 1) Eₙ(x + h))` in every
commutative `ℚ`-algebra (DLMF 24.14.3). -/
theorem sum_choose_mul_euler_mul_euler {A : Type*} [CommRing A] [Algebra ℚ A] (x h : A)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : A) * aeval h (euler k) * aeval x (euler (n - k)) =
      2 * (aeval (x + h) (euler (n + 1)) - (x + h - 1) * aeval (x + h) (euler n)) := by
  set P : ℕ → A[X] := fun j => (euler j).map (algebraMap ℚ A) with hP
  have hE (j : ℕ) : (P j).comp (X + 1) + P j = 2 * X ^ j :=
    map_euler_comp_X_add_one_add (algebraMap ℚ A) j
  have h2 : IsSMulRegular A (2 : ℕ) := by
    have := HasUniqueDiv.of_module_rat A
    exact nsmul_right_injective two_ne_zero
  -- The difference equation at `X + h`.
  have hQ (j : ℕ) : ((P j).comp (X + C h)).comp (X + 1) + (P j).comp (X + C h) =
      2 * (X + C h) ^ j := by
    have hshift : (X + C h : A[X]).comp (X + 1) = (X + 1 : A[X]).comp (X + C h) := by
      simp [add_right_comm]
    rw [comp_assoc, hshift, ← comp_assoc, ← add_comp, hE]
    simp only [mul_comp, pow_comp, X_comp, ofNat_comp, Nat.cast_ofNat]
  -- The translation formula `Eₙ(X + h) = ∑_{k ≤ n} (n choose k) Eₖ(h) X^(n-k)` in `A[X]`.
  have htrans : (P n).comp (X + C h) =
      ∑ k ∈ range (n + 1), (n.choose k : A[X]) * C (aeval h (euler k)) * X ^ (n - k) := by
    rw [hP, comp_eq_aeval, aeval_map_algebraMap, add_comm, aeval_add_euler]
    simp only [← algebraMap_eq, aeval_algebraMap_apply]
  -- Both sides, as polynomials in `x`, solve `q(X + 1) + q(X) = 2 Eₙ(X + h)`.
  have key : ∑ k ∈ range (n + 1), (n.choose k : A[X]) * C (aeval h (euler k)) * P (n - k) =
      2 * ((P (n + 1)).comp (X + C h) - (X + C h - 1) * (P n).comp (X + C h)) := by
    refine comp_X_add_C_add_self_injective h2 1 ?_
    simp only [C_1]
    trans 2 * (P n).comp (X + C h)
    · rw [sum_comp, ← sum_add_distrib, htrans, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [mul_comp, natCast_comp, C_comp]
      linear_combination (n.choose k : A[X]) * C (aeval h (euler k)) * hE (n - k)
    · simp only [mul_comp, sub_comp, add_comp, X_comp, C_comp, one_comp, ofNat_comp]
      linear_combination 2 * (X + C h) * hQ n - 2 * hQ (n + 1)
  simpa [hP, eval_finsetSum, eval_comp, eval_map_algebraMap] using congrArg (eval x) key

end Polynomial
