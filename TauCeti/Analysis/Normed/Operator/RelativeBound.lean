/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Operator norm bounds from relative bounds

A perturbation estimate for a bounded operator `S` often bounds the error at a vector `x` by a
multiple of `‖x‖` and a multiple of `‖S x‖`. This file turns such a pointwise estimate into a bound
for the operator norm of the difference (`ContinuousLinearMap.opNorm_sub_le_of_forall_norm_le`).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- If `‖T x - S x‖ ≤ a ‖x‖ + b ‖S x‖` for every `x`, with `0 ≤ a` and `0 ≤ b`, then
`‖T - S‖ ≤ a + b ‖S‖`. -/
theorem opNorm_sub_le_of_forall_norm_le (T S : E →SL[σ] F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, ‖T x - S x‖ ≤ a * ‖x‖ + b * ‖S x‖) : ‖T - S‖ ≤ a + b * ‖S‖ := by
  refine opNorm_le_bound _ (by positivity) fun x ↦ (h x).trans ?_
  rw [add_mul, mul_assoc]
  gcongr
  exact S.le_opNorm x

end ContinuousLinearMap

end
