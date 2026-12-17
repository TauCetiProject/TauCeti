/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds

/-!
# Shifted weights on admissible theta-lift data

The shift at index `i` adds `(i + 1) * r ^ 8` to the base weight. On admissible data,
these shifts are bounded by `x ^ 42` through index `4m`. A weight at least as large as
the smaller cutoff weight can absorb the shift at a logarithmic cost of at most `1/x`.
In particular the weights of the lifts, which use even shift indices, are at most `2b`.
The half-gap `r ^ 8` is also at least `5 r`.

The bounds are those of `New.Data.shiftedWeight_mem_Icc`, `New.Data.log_shiftedWeight_le`
and `New.Data.liftWeight_le_two_mul_b` in `grh/src/New/Reduction/Data/LevelAndTwists.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Real Set
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The half-gap `(3 ^ e') ^ 8` is at least `5 · 3 ^ e'`. -/
theorem five_mul_rank_le_halfGap (D : AdmissibleData P vacuumBound x) :
    5 * 3 ^ D.e' ≤ ((3 : ℕ) ^ D.e') ^ 8 := by
  have hr3 : 3 ≤ 3 ^ D.e' := le_self_pow (by norm_num) D.e'_pos.ne'
  rw [pow_succ _ 7]
  exact Nat.mul_le_mul_right _ (le_trans (by norm_num : 5 ≤ 3 ^ 7) (Nat.pow_le_pow_left hr3 7))

/-- Through shift index `4m`, the increase in any base weight is at most `x ^ 42`. -/
theorem shiftedWeight_mem_Icc (D : AdmissibleData P vacuumBound x) (κ : ℕ) {i : ℕ}
    (hi : i ≤ 4 * 2 ^ D.e) :
    κ + (i + 1) * ((3 : ℕ) ^ D.e') ^ 8 ∈ Icc κ (κ + x ^ 42) := by
  exact OneSidedBound.shiftedWeight_mem_Icc D.three_pow_eight_le_cutoff
    D.chainLength_sq_mem.2 D.rank_mem.2 hi

/-- At or above the smaller cutoff weight, shifts through `4m` add at most `1/x` to the
logarithm of the weight. In particular this holds for either branch of the cutoff weight. -/
theorem log_shiftedWeight_le (D : AdmissibleData P vacuumBound x) {κ i : ℕ}
    (hκ : x * D.b / D.x₁ ≤ κ) (hi : i ≤ 4 * 2 ^ D.e) :
    log ((κ + (i + 1) * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℝ) ≤ log (κ : ℝ) + 1 / x := by
  have hx := D.pow_x_le_x₁_of_le (by decide : 44 ≤ 10 ^ 6)
  have h₁ := D.pow_x₁_le_b_of_le (by decide : 44 ≤ 10 ^ 6)
  have hbase : x ^ 43 ≤ κ := ((cutoffWeight_mem_Icc (k := 43) D.x_pos hx h₁).1).trans hκ
  have hshift := (D.shiftedWeight_mem_Icc 0 hi).2
  exact OneSidedBound.log_shiftedWeight_le hbase (by simpa only [zero_add] using hshift)

/-- A shift through `4m` of a base weight at most `b` stays at most `2b`. For the lift
weights, taking shift index `2j` gives this bound through lift index `2m`. -/
theorem shiftedWeight_le_two_mul (D : AdmissibleData P vacuumBound x) {κ i : ℕ}
    (hκ : κ ≤ D.b) (hi : i ≤ 4 * 2 ^ D.e) :
    κ + (i + 1) * ((3 : ℕ) ^ D.e') ^ 8 ≤ 2 * D.b := by
  exact OneSidedBound.shiftedWeight_le_two_mul D.three_pow_eight_le_cutoff
    D.chainLength_sq_mem.2 D.rank_mem.2 hi hκ (D.pow_x_le_b (by decide))

end TauCeti.OneSidedBound.AdmissibleData
