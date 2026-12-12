/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Linear independence of products of linear factors

Over an integral domain, take left roots `a 0, …, a (k - 1)` and right roots `b 0, …, b (k - 1)`,
with no left root equal to a right root. Then the `k + 1` products
`(X - a r) ⋯ (X - a (k - 1)) (X - b 0) ⋯ (X - b (r - 1))`, `r ≤ k`, are linearly independent:
evaluating a vanishing combination at `b 0` kills every product but the first, and dividing by
`X - b 0` reduces `k`. With the roots taken from a nondecreasing knot sequence, these products are
the polynomials `(X - t (j + 1)) ⋯ (X - t (j + k))` of Marsden's identity for B-splines.

## Main results

* `Polynomial.eq_zero_of_sum_C_mul_prod_eq_zero`: the linear independence above.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Products of linear factors with left roots `a r, …, a (k - 1)` and right roots
`b 0, …, b (r - 1)`, for `r ≤ k`, are linearly independent when no left root is a right root:
evaluating at `b 0` kills every product but the first, and dividing by `X - b 0` reduces `k`. -/
theorem eq_zero_of_sum_C_mul_prod_eq_zero (k : ℕ) (a b : ℕ → R)
    (hab : ∀ p < k, ∀ m, a p ≠ b m) (c : ℕ → R)
    (h : ∑ r ∈ range (k + 1), C (c r) *
      ((∏ m ∈ range (k - r), (X - C (a (r + m)))) * ∏ m ∈ range r, (X - C (b m))) = 0) :
    ∀ r < k + 1, c r = 0 := by
  induction k generalizing a b c with
  | zero => simpa using h
  | succ k ih =>
    rw [sum_range_succ'] at h
    have hfac (r : ℕ) : ∏ m ∈ range (r + 1), (X - C (b m)) =
        (X - C (b 0)) * ∏ m ∈ range r, (X - C (b (m + 1))) := by
      rw [prod_range_succ', mul_comm]
    simp_rw [hfac, Nat.add_sub_add_right, ← mul_assoc, mul_comm _ (X - C (b 0)), mul_assoc,
      ← mul_sum] at h
    have h0 : c 0 = 0 := by
      have he := congrArg (eval (b 0)) h
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add,
        prod_range_zero, mul_one, eval_zero, eval_prod, Nat.sub_zero] at he
      refine (mul_eq_zero.1 he).resolve_right ?_
      exact prod_ne_zero_iff.2 fun m hm => sub_ne_zero.2 (hab m (by simpa using hm) 0).symm
    rw [h0, map_zero, zero_mul, add_zero, mul_eq_zero] at h
    have h' := h.resolve_left (X_sub_C_ne_zero _)
    have hrest := ih (fun p => a (p + 1)) (fun m => b (m + 1))
      (fun p hp m => hab (p + 1) (by omega) (m + 1)) (fun r => c (r + 1))
      (by simpa only [Nat.add_right_comm _ 1, add_assoc] using h')
    intro r hr
    rcases r with _ | r
    · exact h0
    · exact hrest r (by omega)

end Polynomial
