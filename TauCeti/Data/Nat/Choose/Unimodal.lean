/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Choose.Basic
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
Reusken's smoothing estimate.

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

/-- The strict increasing half of binomial-coefficient unimodality: `C(n, r) < C(n, r + 1)`
while `2 * (r + 1) ≤ n`. -/
theorem choose_lt_choose_succ_of_two_mul_succ_le {n r : ℕ} (h : 2 * (r + 1) ≤ n) :
    n.choose r < n.choose (r + 1) := by
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have hlt : r + 1 < n - r := by omega
  have hmul : n.choose r * (r + 1) < n.choose (r + 1) * (r + 1) := by
    calc
      n.choose r * (r + 1) < n.choose r * (n - r) :=
        Nat.mul_lt_mul_of_pos_left hlt hpos
      _ = n.choose (r + 1) * (r + 1) := (Nat.choose_succ_right_eq n r).symm
  exact Nat.lt_of_mul_lt_mul_right hmul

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

end Nat
