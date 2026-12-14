/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.BigOperators.Intervals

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
* `Polynomial.eq_zero_of_sum_C_mul_prod_Icc_eq_zero`: consecutive products across a strict
  increase in a monotone sequence.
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

/-- For a monotone sequence `t`, the products `(X - t (j + 1)) ⋯ (X - t (j + k))` with
`l - k ≤ j ≤ l` are linearly independent when `t l < t (l + 1)`. -/
theorem eq_zero_of_sum_C_mul_prod_Icc_eq_zero [Preorder R] {t : ℕ → R} (ht : Monotone t)
    {k l : ℕ} (hkl : k ≤ l) (hl : t l < t (l + 1)) (c : ℕ → R)
    (h : ∑ r ∈ Finset.range (k + 1),
      C (c r) * ∏ j ∈ Finset.Icc 1 k, (X - C (t (l - k + r + j))) = 0) :
    ∀ r < k + 1, c r = 0 := by
  refine eq_zero_of_sum_C_mul_prod_eq_zero k (fun p => t (l - k + 1 + p))
    (fun m => t (l + 1 + m)) (fun p hp m => ?_) c ?_
  · exact ((ht (by omega)).trans_lt (hl.trans_le (ht (by omega)))).ne
  · rw [← h]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [Finset.prod_Icc_one_eq_prod_range, ← Nat.sub_add_cancel hr', Finset.prod_range_add,
      Nat.sub_add_cancel hr']
    congr 2
    · exact Finset.prod_congr rfl fun m _ => by rw [show l - k + r + (m + 1) = l - k + 1 + (r + m)
        by omega]
    · exact Finset.prod_congr rfl fun m _ => by rw [show l - k + r + (k - r + m + 1) = l + 1 + m
        by omega]

end Polynomial
