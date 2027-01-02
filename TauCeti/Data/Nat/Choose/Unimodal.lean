/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-!
# Unimodality of a row of binomial coefficients

Mathlib's `Nat.choose_le_succ_of_lt_half_left` says that `C(n, k)` increases while `k < n / 2`.
This file adds the decreasing half, `Nat.choose_succ_le_of_half_le`: `C(n, k + 1) ≤ C(n, k)` for
`n / 2 ≤ k`. Together they compute the total variation of the row `C(n, 0), …, C(n, n)`: it rises
from `1` to the middle coefficient `C(n, n / 2)` and falls back to `1`, so
`∑_{k < n} |C(n, k + 1) - C(n, k)| = 2 C(n, n / 2) - 2`
(`Nat.sum_range_abs_choose_succ_sub_choose`).

The total variation is the sum of the absolute values of the coefficients of the polynomial
`(1 - X) (1 + X) ^ n` other than its two extreme ones `1` and `-X ^ (n + 1)`, which is how it enters
Reusken's smoothing estimate. Since
`C(n + 1, k + 1) |2(k + 1) - (n + 1)| = (n + 1) |C(n, k + 1) - C(n, k)|`, the total variation of
row `n` also gives twice the unnormalized absolute first central moment of row `n + 1`, once the
two endpoint terms, each `n + 1`, are added. Stated for row `n`, this is
`∑_{k ≤ n} C(n, k) |2k - n| = 2n C(n - 1, ⌊(n - 1) / 2⌋)`
(`Nat.sum_range_choose_mul_abs_two_mul_sub`).

-/

public section

namespace Nat

open Finset

/-- `C(n, k)` decreases in `k` once `k` reaches `n / 2`. This is the decreasing half of the
unimodality of the row `C(n, ·)`, whose increasing half is `Nat.choose_le_succ_of_lt_half_left`. -/
theorem choose_succ_le_of_half_le {n r : ℕ} (h : n / 2 ≤ r) :
    n.choose (r + 1) ≤ n.choose r := by
  refine Nat.le_of_mul_le_mul_right ?_ (succ_pos r)
  rw [choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The total variation of the row of binomial coefficients `C(n, 0), …, C(n, n)` is
`2 C(n, n / 2) - 2`: the row rises from `1` to its middle coefficient and falls back to `1`. -/
theorem sum_range_abs_choose_succ_sub_choose (n : ℕ) :
    ∑ k ∈ range n, |(n.choose (k + 1) : ℤ) - n.choose k| = 2 * n.choose (n / 2) - 2 := by
  have hle : n / 2 ≤ n := n.div_le_self 2
  rw [← sum_range_add_sum_Ico _ hle]
  have hup : ∑ k ∈ range (n / 2), |(n.choose (k + 1) : ℤ) - n.choose k| =
      ∑ k ∈ range (n / 2), ((n.choose (k + 1) : ℤ) - n.choose k) := by
    refine sum_congr rfl fun k hk => abs_of_nonneg (sub_nonneg.2 ?_)
    exact_mod_cast choose_le_succ_of_lt_half_left (mem_range.1 hk)
  have hdown : ∑ k ∈ Ico (n / 2) n, |(n.choose (k + 1) : ℤ) - n.choose k| =
      -∑ k ∈ Ico (n / 2) n, ((n.choose (k + 1) : ℤ) - n.choose k) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => abs_of_nonpos (sub_nonpos.2 ?_)
    exact_mod_cast choose_succ_le_of_half_le (mem_Ico.1 hk).1
  rw [hup, hdown, sum_range_sub (fun k => (n.choose k : ℤ)),
    sum_Ico_sub (f := fun k => (n.choose k : ℤ)) hle]
  simp only [choose_zero_right, choose_self, cast_one]
  ring

/-- Twice the unnormalized absolute first central moment of the binomial row `C(n, 0), …, C(n, n)`
is `∑_{k ≤ n} C(n, k) |2k - n| = 2n C(n - 1, ⌊(n - 1) / 2⌋)`. For `n = 0` both sides are `0`. -/
theorem sum_range_choose_mul_abs_two_mul_sub (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * |2 * (k : ℤ) - n| =
      2 * n * (n - 1).choose ((n - 1) / 2) := by
  rcases n with _ | r
  · simp
  -- Each interior term reduces to `r + 1` times a consecutive difference in row `r`.
  have hterm (k : ℕ) :
      ((r + 1).choose (k + 1) : ℤ) * (2 * (k + 1 : ℤ) - (r + 1)) =
        (r + 1) * ((r.choose k : ℤ) - r.choose (k + 1)) := by
    have hmul : ((r + 1).choose (k + 1) : ℤ) * (k + 1) = (r + 1) * r.choose k := by
      exact_mod_cast (add_one_mul_choose_eq r k).symm
    have hpas : ((r + 1).choose (k + 1) : ℤ) = r.choose k + r.choose (k + 1) := by
      exact_mod_cast choose_succ_succ r k
    calc ((r + 1).choose (k + 1) : ℤ) * (2 * (k + 1 : ℤ) - (r + 1))
        = 2 * (((r + 1).choose (k + 1) : ℤ) * (k + 1)) -
            (r + 1) * ((r + 1).choose (k + 1) : ℤ) := by ring
      _ = 2 * ((r + 1) * (r.choose k : ℤ)) -
            (r + 1) * ((r.choose k : ℤ) + r.choose (k + 1)) := by rw [hmul, hpas]
      _ = (r + 1) * ((r.choose k : ℤ) - r.choose (k + 1)) := by ring
  have hpos : (0 : ℤ) ≤ r + 1 := by omega
  have hmid : ∑ k ∈ range r,
      ((r + 1).choose (k + 1) : ℤ) * |2 * ((k : ℤ) + 1) - ((r : ℤ) + 1)| =
      (r + 1) * (2 * r.choose (r / 2) - 2) := by
    rw [← sum_range_abs_choose_succ_sub_choose r, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have h := congrArg abs (hterm k)
    rwa [abs_mul, abs_of_nonneg (cast_nonneg _), abs_mul, abs_of_nonneg hpos,
      abs_sub_comm (r.choose k : ℤ)] at h
  rw [sum_range_succ', sum_range_succ]
  simp only [choose_zero_right, choose_self, cast_one, cast_zero, mul_zero,
    zero_sub, abs_neg, one_mul, cast_add, add_tsub_cancel_right]
  rw [hmid, abs_of_nonneg hpos,
    show 2 * ((r : ℤ) + 1) - ((r : ℤ) + 1) = (r : ℤ) + 1 by ring, abs_of_nonneg hpos]
  ring

end Nat
