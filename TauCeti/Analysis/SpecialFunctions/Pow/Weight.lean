/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Polynomial weights of linear combinations

The weight of a linear combination with coefficients of norm at most one is controlled
by a product of weights, so growth bounds separate into one factor per variable.
-/

public section

namespace TauCeti

/-- The polynomial weight of a sum with contractive coefficients is bounded by the
product of the two weights. -/
theorem one_add_norm_smul_add_smul_pow_le {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {a b : 𝕜} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (x y : E) (m : ℕ) :
    (1 + ‖a • x + b • y‖) ^ m ≤ (1 + ‖x‖) ^ m * (1 + ‖y‖) ^ m := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((one_add_norm_add_le _ _).trans ?_) m
  rw [norm_smul, norm_smul]
  gcongr
  · exact mul_le_of_le_one_left (norm_nonneg _) ha
  · exact mul_le_of_le_one_left (norm_nonneg _) hb

end TauCeti
