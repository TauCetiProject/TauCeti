/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The antisymmetrization of a continuous bilinear map

For a continuous bilinear map `T` on a seminormed space, the antisymmetrization
`T - T.flip : (v, w) ↦ T v w - T w v` has operator norm at most `2 * ‖T‖`
(`ContinuousLinearMap.norm_sub_flip_le`). For `T` the derivative of a one-form, `T - T.flip` is its
exterior derivative.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- The antisymmetrization of a continuous bilinear map `T` (or of a map semilinear in both
arguments) has operator norm at most `2 * ‖T‖`. -/
theorem norm_sub_flip_le (T : E →SL[σ] E →SL[σ] F) : ‖T - T.flip‖ ≤ 2 * ‖T‖ := by
  have h := norm_sub_le T T.flip
  rw [T.opNorm_flip] at h
  exact h.trans_eq (two_mul _).symm

end ContinuousLinearMap
