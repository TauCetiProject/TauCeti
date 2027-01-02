/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Data.List.Unimodal

import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.SuccPred.Nat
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

It also records that the row `(List.range (n + 1)).map n.choose` is unimodal in the sense of
`List.IsUnimodal` (`List.isUnimodal_choose`).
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

end Nat

namespace List

/-- **Rows of Pascal's triangle are unimodal.** For every `n`, the list of binomial coefficients
`C(n, 0), C(n, 1), …, C(n, n)` is unimodal. -/
theorem isUnimodal_choose (n : ℕ) :
    ((List.range (n + 1)).map n.choose).IsUnimodal := by
  have h : (List.range (n + 1)).map n.choose = List.ofFn fun i : Fin (n + 1) ↦ n.choose i := by
    simpa only [List.length_range, List.getElem_range, Fin.val_cast] using
      (List.ofFn_getElem_eq_map (List.range (n + 1)) n.choose).symm
  rw [h]
  refine isUnimodal_ofFn_of_symm n n.choose (fun i hi ↦ Nat.choose_symm hi) ?_
  exact monotoneOn_of_le_add_one Set.ordConnected_Iic fun a _ _ ha ↦
    Nat.choose_le_succ_of_lt_half_left (Nat.lt_of_succ_le (Set.mem_Iic.1 ha))

end List
