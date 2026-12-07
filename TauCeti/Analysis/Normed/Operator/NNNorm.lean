/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Strict operator-norm witnesses on seminormed spaces

A continuous semilinear map over an isometric scalar homomorphism exceeds every strict lower
bound on its operator norm at some point of the open unit ball, even with a seminormed domain.
-/

public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [DenselyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]

/-- A strict lower bound on the operator norm is exceeded on the open unit ball.
This extends `ContinuousLinearMap.exists_lt_apply_of_lt_opNNNorm` to seminormed domains. -/
theorem exists_lt_apply_of_lt_opNNNorm_of_seminormed (f : E →SL[σ₁₂] F) {r : ℝ≥0}
    (hr : r < ‖f‖₊) : ∃ x : E, ‖x‖₊ < 1 ∧ r < ‖f x‖₊ := by
  obtain ⟨y, hy⟩ := f.exists_mul_lt_apply_of_lt_opNNNorm hr
  have hy' : ‖y‖₊ ≠ 0 := fun h ↦ by
    have hbound := f.le_opNNNorm y
    rw [h, mul_zero] at hy hbound
    exact (hy.trans_le hbound).false
  have hfy : ‖f y‖₊ ≠ 0 := hy.ne_zero
  rw [← inv_inv ‖f y‖₊, NNReal.lt_inv_iff_mul_lt (inv_ne_zero hfy), mul_assoc, mul_comm ‖y‖₊, ←
    mul_assoc, ← NNReal.lt_inv_iff_mul_lt hy'] at hy
  obtain ⟨k, hk₁, hk₂⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 hy
  refine ⟨k • y, (nnNorm_smul k y).symm ▸ (NNReal.lt_inv_iff_mul_lt hy').1 hk₂, ?_⟩
  rwa [map_smulₛₗ f, nnNorm_smul, ← div_lt_iff₀ hfy.bot_lt, div_eq_mul_inv,
    RingHomIsometric.nnNorm_map]

end ContinuousLinearMap
