/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Parameter
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin.ArithmeticProgression

/-!
# Interlacing of the doubled target row

For positive even `k` and `k ≤ 2 κ + 4 g`, the first `k` entries of the negated shifted doubled
target row `-(2 ς_n) - 1` and the first `k - 1` entries of the doubled target row `2 ς_n`
interlace (`TauCeti.OneSidedBound.sum_ite_targetParameter_sub_mem_Icc`). This is the base case
`m = 0` of the interlacing of the doubled grid parameters at the middle of the last path.

## Main results

* `TauCeti.OneSidedBound.sum_ite_targetParameter_sub_mem_Icc`: for positive even `k` with
  `k ≤ 2 κ + 4 g` and every integer `x`, the number of the first `k` entries of `-(2 ς_n) - 1`
  strictly above `x`, minus the number of the first `k - 1` entries of `2 ς_n` strictly above `x`,
  lies between the indicators of `x < 2 ς_{k - 1}` and `x < -(2 ς_{k - 1}) - 1`.

## Attribution

Adapted from `New.Data.sum_ite_targetParameter_sub_sum_ite_mem_Icc` in
`src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- For positive even `k` with `k ≤ 2 κ + 4 g` and every integer `x`, the number of the first `k`
entries of `-(2 ς_n) - 1` strictly above `x`, minus the number of the first `k - 1` entries of
`2 ς_n` strictly above `x` (where `ς = targetParameter k κ g`), lies between the indicators of
`x < 2 ς_{k - 1}` and `x < -(2 ς_{k - 1}) - 1`. -/
theorem sum_ite_targetParameter_sub_mem_Icc {k κ g : ℕ} (hk : 0 < k) (hke : Even k)
    (hkg : k ≤ 2 * κ + 4 * g) (x : ℤ) :
    ∑ n ∈ range k, (if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0) -
        ∑ n ∈ range (k - 1), (if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0) ∈
      Set.Icc (if x < 2 * targetParameter k κ g (k - 1) then (1 : ℤ) else 0)
        (if x < -(2 * targetParameter k κ g (k - 1)) - 1 then 1 else 0) := by
  have hk₂ : k % 2 = 0 := Nat.even_iff.mp hke
  have h_falling (n : Fin (k - 1)) : 2 * targetParameter k κ g n = (k : ℤ) - 2 - 2 * n := by
    rw [targetParameter_of_succ_lt _ _ (by omega)]
    omega
  have h_rising (n : Fin (k - 1)) :
      -(2 * targetParameter k κ g n) - 1 = 1 - (k : ℤ) + 2 * n := by
    rw [h_falling n]
    ring
  have h_next : targetParameter k κ g (k - 1) = (g : ℤ) - (κ + 3 * g) := by
    have h0 := targetParameter_sub_one_add hk κ g 0
    rw [add_zero] at h0
    rw [h0]
    push_cast
    ring
  have h_range : range k = range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
  rw [h_range, sum_range_succ, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    Set.mem_Icc]
  simp_rw [h_rising, h_falling, Fin.sum_ite_lt_sub_mul (by norm_num : (0 : ℤ) < 2),
    Fin.sum_ite_lt_add_mul (by norm_num : (0 : ℤ) < 2), h_next]
  omega

end TauCeti.OneSidedBound
