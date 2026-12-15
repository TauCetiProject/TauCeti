/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Products of polynomial weights

The weight `(1 + ‖x‖) ^ m` of a linear combination with coefficients of norm at most one is
controlled by a product of weights, so growth bounds separate into one factor per variable.
Products of weights are monotone in the exponents.

## Main results

* `TauCeti.one_add_norm_smul_add_smul_pow_le`: `(1 + ‖a • x + b • y‖) ^ m ≤
  (1 + ‖x‖) ^ m (1 + ‖y‖) ^ m` for `‖a‖, ‖b‖ ≤ 1`.
* `TauCeti.one_add_norm_pow_mul_one_add_norm_pow_le`: `(1 + ‖x‖) ^ i (1 + ‖y‖) ^ j ≤
  (1 + ‖x‖) ^ m (1 + ‖y‖) ^ n` for `i ≤ m` and `j ≤ n`.
-/

public section

namespace TauCeti

/-- The polynomial weight of a sum with contractive coefficients is bounded by the
product of the two weights. -/
theorem one_add_norm_smul_add_smul_pow_le {𝕜 E : Type*} [SeminormedAddGroup 𝕜]
    [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {a b : 𝕜} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (x y : E) (m : ℕ) :
    (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((one_add_norm_add_le _ _).trans ?_) m
  gcongr
  · exact (norm_smul_le a x).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  · exact (norm_smul_le b y).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

/-- A product of two polynomial weights is monotone in the exponents. -/
theorem one_add_norm_pow_mul_one_add_norm_pow_le {D E : Type*} [SeminormedAddGroup D]
    [SeminormedAddGroup E] (x : D) (y : E) {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ j ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ n := by
  gcongr <;> simp

end TauCeti
