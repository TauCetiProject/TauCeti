/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.DefiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Checks for the recurrences of definite sums

For the binomial coefficients `C(n, k)`, extended by `0` to `k < 0`:

* `2 C(n, k) - C(n + 1, k) = C(n, k) - C(n, k - 1)` gives `∑ₖ C(n, k) = 2 ^ n`;
* `(n + 1) C(n + 1, k)² - 2 (2 n + 1) C(n, k)² = G(n, k + 1) - G(n, k)` with
  `G(n, k) = -(3 n - 2 k + 3) C(n, k - 1)²` gives `(n + 1) f(n + 1) = 2 (2 n + 1) f(n)` for
  `f(n) = ∑ₖ C(n, k)²`.
-/

public section

open Polynomial

namespace TauCeti.DefiniteSumChecks

/-- The binomial coefficient `C(n, k)`, extended by `0` to `k < 0`. -/
def binom (n : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then n.choose k.toNat else 0

/-- The value of `binom` at a natural number `k`. -/
theorem binom_natCast (n m : ℕ) : binom n m = n.choose m := by simp [binom]

/-- The value of `binom` at `k < 0`. -/
theorem binom_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binom n k = 0 := by
  simp [binom, not_le.2 hk]

/-- Each `C(n, ·)` has finite support. -/
theorem hasFiniteSupport_binom (n : ℕ) : (binom n).HasFiniteSupport := by
  refine (Set.finite_Icc (0 : ℤ) n).subset fun k hk ↦ ?_
  by_contra h
  refine hk ?_
  obtain hk | hk := lt_or_ge k 0
  · exact binom_of_neg n hk
  lift k to ℕ using hk
  rw [binom_natCast, Nat.choose_eq_zero_of_lt (by simpa using h), Nat.cast_zero]

/-- Pascal's rule `C(n + 1, k) = C(n, k) + C(n, k - 1)` on `ℕ × ℤ`. -/
theorem binom_succ (n : ℕ) (k : ℤ) : binom (n + 1) k = binom n k + binom n (k - 1) := by
  obtain hk | hk := lt_or_ge k 0
  · simp [binom_of_neg, hk, show k - 1 < 0 by omega]
  lift k to ℕ using hk
  obtain _ | m := k
  · simp [binom]
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega, binom_natCast, binom_natCast, binom_natCast,
      Nat.choose_succ_succ', add_comm, Nat.cast_add]

/-- `k C(n, k) = (n - k + 1) C(n, k - 1)` on `ℕ × ℤ`. -/
theorem mul_binom (n : ℕ) (k : ℤ) : k * binom n k = (n - k + 1) * binom n (k - 1) := by
  obtain hk | hk := lt_or_ge k 0
  · simp [binom_of_neg, hk, show k - 1 < 0 by omega]
  lift k to ℕ using hk
  obtain _ | m := k
  · simp [binom]
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega, binom_natCast, binom_natCast]
  obtain h | h := le_or_gt m n
  · have := congrArg (Nat.cast (R := ℤ)) (Nat.choose_succ_right_eq n m)
    push_cast [Nat.cast_sub h] at this ⊢
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

/-- The recurrence `2 f(n) - f(n + 1) = 0` for `f(n) = ∑ₖ C(n, k)`. -/
theorem finsum_binom_succ (n : ℕ) : ∑ᶠ k, binom (n + 1) k = 2 * ∑ᶠ k, binom n k := by
  have h := sum_mul_finsum_eq_zero_of_telescoping (J := 1) (n := n) ![2, -1] (F := binom)
    (G := fun n k ↦ binom n (k - 1))
    (fun k ↦ by simp [Fin.sum_univ_two, binom_succ]; ring)
    (fun j _ ↦ hasFiniteSupport_binom _)
    ((hasFiniteSupport_binom n).fun_comp_of_injective (sub_left_injective (b := 1)))
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_ofNat, eval_neg, eval_one] at h
  linear_combination -h

/-- `∑ₖ C(n, k) = 2 ^ n`. -/
example (n : ℕ) : ∑ᶠ k, binom n k = 2 ^ n := by
  induction n with
  | zero =>
    rw [finsum_eq_single _ 0 fun k hk ↦ ?_]
    · simp [binom]
    · obtain h | h := lt_or_ge k 0
      · exact binom_of_neg 0 h
      lift k to ℕ using h
      rw [binom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  | succ n ih => rw [finsum_binom_succ, ih, pow_succ']

/-- The recurrence `(n + 1) f(n + 1) = 2 (2 n + 1) f(n)` for `f(n) = ∑ₖ C(n, k)²`. -/
example (n : ℕ) :
    (n + 1) * ∑ᶠ k, binom (n + 1) k ^ 2 = 2 * (2 * n + 1) * ∑ᶠ k, binom n k ^ 2 := by
  have hsupp (n : ℕ) : (fun k ↦ binom n k ^ 2).HasFiniteSupport :=
    (hasFiniteSupport_binom n).fun_comp (zero_pow two_ne_zero)
  have h := sum_mul_finsum_eq_zero_of_telescoping (J := 1) (n := n)
    ![-(2 * (2 * X + 1)), X + 1] (F := fun n k ↦ binom n k ^ 2)
    (G := fun n k ↦ -(3 * n - 2 * k + 3) * binom n (k - 1) ^ 2)
    (fun k ↦ by
      simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_neg, eval_ofNat,
        eval_one, eval_X, binom_succ, add_sub_cancel_right]
      linear_combination (2 * binom n (k - 1) - 2 * binom n k) * mul_binom n k)
    (fun j _ ↦ hsupp _)
    (((hsupp n).fun_comp_of_injective (sub_left_injective (b := (1 : ℤ)))).subset fun k hk hk' ↦
      hk (by simp_all))
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_neg, eval_ofNat,
    eval_one, eval_X] at h
  linear_combination h

end TauCeti.DefiniteSumChecks
