/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric decay at rate `1 - 1 / n` against a natural number

Since `(1 - 1 / n) ^ n ≤ e⁻¹ < 1 / 2`, a quantity that shrinks by the factor `1 - 1 / n` in each
step is at least halved in `n` steps. So `n * Nat.clog 2 m` steps shrink it by a factor of at
least `m`.

## Main results

* `Real.one_sub_one_div_pow_le_half`: `(1 - 1 / n) ^ n ≤ 1 / 2` for `n ≠ 0`.
* `Real.one_sub_one_div_pow_mul_clog_mul_le_one`: `(1 - 1 / n) ^ (n * Nat.clog 2 m) * m ≤ 1` for
  `n ≠ 0`.
-/

public section

namespace Real

/-- For a natural number `n ≠ 0`, `(1 - 1 / n) ^ n ≤ 1 / 2`. -/
theorem one_sub_one_div_pow_le_half {n : ℕ} (hn : n ≠ 0) : (1 - 1 / n : ℝ) ^ n ≤ 1 / 2 :=
  (one_sub_div_pow_le_exp_neg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))).trans
    exp_neg_one_lt_half.le

/-- For natural numbers `n ≠ 0` and `m`, `(1 - 1 / n) ^ (n * Nat.clog 2 m) * m ≤ 1`. -/
theorem one_sub_one_div_pow_mul_clog_mul_le_one {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (1 - 1 / n : ℝ) ^ (n * Nat.clog 2 m) * m ≤ 1 := by
  have hm : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog one_lt_two m
  calc (1 - 1 / n : ℝ) ^ (n * Nat.clog 2 m) * m
      ≤ (1 / 2) ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m := by
        rw [pow_mul]
        gcongr
        · exact pow_nonneg (Nat.one_sub_one_div_cast_nonneg n) n
        · exact one_sub_one_div_pow_le_half hn
    _ = 1 := by rw [← mul_pow]; norm_num

end Real
