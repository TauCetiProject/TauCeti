/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

/-!
# The logarithm remainder after the linear term

## Main results

* `NormedSpace.norm_log_one_add_sub_self_le`: `‖log (1 + x) - x‖ ≤ ‖x‖²` for `‖x‖ ≤ 1 / 2` in a
  complete normed `ℚ`-algebra.
-/

public section

namespace NormedSpace

/-- In a complete normed `ℚ`-algebra, the logarithm series at `1 + x` differs from `x` by at most
`‖x‖²` when `‖x‖ ≤ 1 / 2`. -/
theorem norm_log_one_add_sub_self_le {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ 2⁻¹) : ‖log (1 + x) - x‖ ≤ ‖x‖ ^ 2 := by
  have hball : ‖(1 + x) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    linarith
  have hlog := hasSum_log_of_norm_sub_one_lt_one ℚ hball
  rw [add_sub_cancel_left] at hlog
  have htail : HasSum (fun k : ℕ ↦ ((-1 : ℚ) ^ (k + 2 + 1) / ((k + 2 : ℕ) : ℚ)) •
      x ^ (k + 2)) (log (1 + x) - x) := by
    convert (hasSum_nat_add_iff' 2).2 hlog using 1
    norm_num [Finset.sum_range_succ]
  have hgeom : HasSum (fun k : ℕ ↦ ‖x‖ ^ 2 / 2 / 2 ^ k) (‖x‖ ^ 2) :=
    hasSum_geometric_two' _
  refine htail.norm_le_of_bounded hgeom fun k ↦ ?_
  have hcoeff : ‖((-1 : ℚ) ^ (k + 2 + 1) / ((k + 2 : ℕ) : ℚ))‖ ≤ (1 : ℝ) / 2 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Rat.norm_cast_real,
      Rat.cast_natCast, Real.norm_natCast]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by exact_mod_cast Nat.le_add_left 2 k)
  calc
    _ ≤ (1 / 2 : ℝ) * ‖x‖ ^ (k + 2) := by
      rw [norm_smul]
      exact mul_le_mul hcoeff (norm_pow_le' x (by omega)) (norm_nonneg _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((2⁻¹ : ℝ) ^ k * ‖x‖ ^ 2) := by
      rw [pow_add]
      gcongr
    _ = _ := by rw [inv_pow]; ring

end NormedSpace
