/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Approximation of an operator read through a continuous linear equivalence

Let `J : F ≃ G` be a continuous linear equivalence and `T : E → G` a bounded operator. An
approximation `A : E → F` of `T` read in `F`, that is, of `J⁻¹ ∘ T`, gives the approximation
`J ∘ A` of `T`, and the error grows by a factor of at most `‖J‖`
(`ContinuousLinearEquiv.norm_comp_sub_le`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- For a continuous linear equivalence `J : F ≃ G`, the distance from `J ∘ A` to `T : E → G` is at
most `‖J‖` times the distance from `J⁻¹ ∘ T` to `A : E → F`. -/
theorem norm_comp_sub_le (J : F ≃L[𝕜] G) (A : E →L[𝕜] F) (T : E →L[𝕜] G) :
    ‖(J : F →L[𝕜] G) ∘L A - T‖ ≤ ‖(J : F →L[𝕜] G)‖ * ‖(J.symm : G →L[𝕜] F) ∘L T - A‖ := by
  have hT : (J : F →L[𝕜] G) ∘L A - T = (J : F →L[𝕜] G) ∘L (A - (J.symm : G →L[𝕜] F) ∘L T) := by
    ext x
    simp
  rw [hT, norm_sub_rev _ A]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end ContinuousLinearEquiv
