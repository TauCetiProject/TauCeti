/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-!
# A weighted sum of binomial coefficients with powers of two

This file evaluates `∑_{i < n} 2^i C(e + i, e)` in closed form, as an identity of integers:

```text
  ∑_{i < n} 2^i C(e + i, e) = (-1)^(e + 1) + 2^n ∑_{i ≤ e} C(n + e, i) (-2)^(e - i).
```

The sum counts the hierarchical basis functions of a sparse grid, grouped by the size of their
level.

## Main results

* `Nat.two_mul_sum_choose_succ_mul_neg_two_pow_sub`: with
  `T(N) = ∑_{i ≤ e} C(N, i) (-2)^(e - i)`, `2 T(N + 1) - T(N) = C(N, e)`.
* `Nat.sum_range_two_pow_mul_choose`: the closed form above.

## References

* H.-J. Bungartz, M. Griebel, *Sparse grids*, Acta Numerica 13 (2004), 147–269, §3, Lemma 3.6,
  (3.62), p. 173.
-/

public section

open Finset

namespace Nat

/-- With `T(N) = ∑_{i ≤ e} C(N, i) (-2)^(e - i)`, the difference `2 T(N + 1) - T(N)` is the
single binomial coefficient `C(N, e)`. -/
theorem two_mul_sum_choose_succ_mul_neg_two_pow_sub (N e : ℕ) :
    2 * ∑ i ∈ range (e + 1), ((N + 1).choose i : ℤ) * (-2) ^ (e - i) -
      ∑ i ∈ range (e + 1), (N.choose i : ℤ) * (-2) ^ (e - i) = N.choose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    -- peel off the top term and factor `-2` out of the others
    have hs (f : ℕ → ℤ) : ∑ i ∈ range (e + 1 + 1), f i * (-2) ^ (e + 1 - i) =
        -2 * ∑ i ∈ range (e + 1), f i * (-2) ^ (e - i) + f (e + 1) := by
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_succ]
      ring
    rw [hs, hs, Nat.choose_succ_succ', Nat.cast_add]
    linear_combination (-2) * ih

/-- The sum `∑_{i < n} 2^i C(e + i, e)` in closed form:
`(-1)^(e + 1) + 2^n ∑_{i ≤ e} C(n + e, i) (-2)^(e - i)`, an identity of integers. -/
theorem sum_range_two_pow_mul_choose (e n : ℕ) :
    (∑ i ∈ range n, 2 ^ i * (e + i).choose e : ℤ) =
      (-1) ^ (e + 1) + 2 ^ n * ∑ i ∈ range (e + 1), ((n + e).choose i : ℤ) * (-2) ^ (e - i) := by
  induction n with
  | zero =>
    -- The sum on the right is the binomial expansion of `(1 + (-2)) ^ e`.
    have h := (add_pow (1 : ℤ) (-2) e).symm
    simp only [one_pow, one_mul] at h
    simp only [range_zero, sum_empty, pow_zero, zero_add, one_mul]
    rw [sum_congr rfl fun _ _ ↦ mul_comm _ _, h]
    norm_num [pow_succ]
  | succ n ih =>
    have h := two_mul_sum_choose_succ_mul_neg_two_pow_sub (n + e) e
    rw [sum_range_succ (fun i ↦ (2 : ℤ) ^ i * ((e + i).choose e : ℤ)) n, ih,
      Nat.add_right_comm n 1 e, Nat.add_comm e n]
    linear_combination (-(2 : ℤ) ^ n) * h

end Nat
