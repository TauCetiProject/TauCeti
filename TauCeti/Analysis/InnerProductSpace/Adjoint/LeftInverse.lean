/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoints of left inverses of linear isometries

The adjoint of a bounded left inverse of a linear isometry between Hilbert spaces does not
decrease norms. This supplies the lower quadratic-form bound for the product of the left inverse
with its adjoint.
-/

public section

open ContinuousLinearMap

variable {𝕜 H W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- If `E` is a bounded left inverse of the linear isometry `J` between Hilbert spaces, then
`‖u‖ ≤ ‖E.adjoint u‖` for every `u`. -/
theorem LinearIsometry.norm_le_norm_adjoint_apply_of_leftInverse (J : H →ₗᵢ[𝕜] W)
    {E : W →L[𝕜] H} (hJ : Function.LeftInverse E J) (u : H) : ‖u‖ ≤ ‖E.adjoint u‖ := by
  have hcomp : E ∘L J.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 H := by
    ext v
    simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.id_apply] using hJ v
  calc
    ‖u‖ = ‖(J.toContinuousLinearMap.adjoint ∘L E.adjoint) u‖ := by
      rw [← adjoint_comp, hcomp]
      simp only [adjoint_id, ContinuousLinearMap.id_apply]
    _ ≤ 1 * ‖E.adjoint u‖ := by
      rw [comp_apply]
      exact le_of_opNorm_le _ J.norm_adjoint_toContinuousLinearMap_le _
    _ = ‖E.adjoint u‖ := one_mul _
