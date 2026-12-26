/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Computing the extended operator norm by ratios

A surjective parametrization of the domain lets one compute an operator norm directly
from test vectors, even when the parameters carry no norm of their own.
-/

public section

namespace ContinuousLinearMap

/-- The extended operator norm is the supremum of the output-to-input norm ratios
over any surjective family of test vectors. -/
theorem opENorm_eq_iSup_div_of_surjective {𝕜 𝕜₂ E F α : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] (D : E →SL[σ] F) {e : α → E}
    (he : Function.Surjective e) : ‖D‖ₑ = ⨆ x, ‖D (e x)‖ₑ / ‖e x‖ₑ := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rcases eq_top_or_lt_top C with rfl | hC
  · simp
  rw [opENorm_le_iff, he.forall, iSup_le_iff]
  exact forall_congr' fun x ↦ (ENNReal.div_le_iff_le_mul (.inr hC.ne) (.inl eNorm_ne_top)).symm

end ContinuousLinearMap
