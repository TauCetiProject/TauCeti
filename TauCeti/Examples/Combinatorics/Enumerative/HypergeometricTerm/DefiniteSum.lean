/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.DefiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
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

-- At parameter one the Gaussian coefficient is the ordinary binomial coefficient.
local notation "binom" => gaussianBinomialInt (1 : ℤ)

/-- The recurrence `2 f(n) - f(n + 1) = 0` for `f(n) = ∑ₖ C(n, k)`. -/
theorem finsum_binom_succ (n : ℕ) : ∑ᶠ k, binom (n + 1) k = 2 * ∑ᶠ k, binom n k := by
  have h := sum_mul_finsum_eq_zero_of_telescoping (J := 1) (n := n) ![2, -1] (F := binom)
    (G := fun n k ↦ binom n (k - 1))
    (fun k ↦ by
      simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, eval_ofNat, eval_neg, eval_one,
        gaussianBinomialInt_succ, one_pow, one_mul, add_sub_cancel_right]
      ring)
    (fun j _ ↦ hasFiniteSupport_gaussianBinomialInt (1 : ℤ) _)
    ((hasFiniteSupport_gaussianBinomialInt (1 : ℤ) n).fun_comp_of_injective
      (sub_left_injective (b := 1)))
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_ofNat, eval_neg, eval_one] at h
  linear_combination -h

/-- `∑ₖ C(n, k) = 2 ^ n`. -/
example (n : ℕ) : ∑ᶠ k, binom n k = 2 ^ n := by
  induction n with
  | zero =>
    rw [finsum_eq_single _ 0 fun k hk ↦ ?_]
    · simp
    · rcases lt_or_gt_of_ne hk with h | h
      · exact gaussianBinomialInt_of_neg _ _ h
      · exact gaussianBinomialInt_eq_zero_of_lt _ (by simpa using h)
  | succ n ih => rw [finsum_binom_succ, ih, pow_succ']

/-- The recurrence `(n + 1) f(n + 1) = 2 (2 n + 1) f(n)` for `f(n) = ∑ₖ C(n, k)²`. -/
example (n : ℕ) :
    (n + 1) * ∑ᶠ k, binom (n + 1) k ^ 2 = 2 * (2 * n + 1) * ∑ᶠ k, binom n k ^ 2 := by
  have hsupp (n : ℕ) : (fun k ↦ binom n k ^ 2).HasFiniteSupport :=
    (hasFiniteSupport_gaussianBinomialInt (1 : ℤ) n).fun_comp (zero_pow two_ne_zero)
  have h := sum_mul_finsum_eq_zero_of_telescoping (J := 1) (n := n)
    ![-(2 * (2 * X + 1)), X + 1] (F := fun n k ↦ binom n k ^ 2)
    (G := fun n k ↦ -(3 * n - 2 * k + 3) * binom n (k - 1) ^ 2)
    (fun k ↦ by
      simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_neg, eval_ofNat,
        eval_one, eval_X, add_sub_cancel_right, Nat.gaussianBinomialInt_one, Nat.binom_succ,
        Nat.cast_add]
      have hstep := n.add_one_mul_binom (R := ℤ) (k - 1)
      simp only [Int.cast_id, sub_add_cancel] at hstep
      linear_combination (2 * (n.binom (k - 1) : ℤ) - 2 * n.binom k) * hstep)
    (fun j _ ↦ hsupp _)
    (Function.HasFiniteSupport.fun_mul_right (fun k : ℤ ↦ -(3 * (n : ℤ) - 2 * k + 3))
      ((hsupp n).fun_comp_of_injective (sub_left_injective (b := (1 : ℤ)))))
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_neg, eval_ofNat,
    eval_one, eval_X] at h
  linear_combination h

end TauCeti.DefiniteSumChecks
