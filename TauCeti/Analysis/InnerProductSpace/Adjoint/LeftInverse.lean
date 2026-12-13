/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Norm bounds for adjoints of left inverses

A bounded right inverse gives a lower norm bound for the adjoint of a map between Hilbert spaces.
This supplies the lower quadratic-form bound for the product of the map with its adjoint when
the right inverse is a contraction.
-/

public section

open ContinuousLinearMap

variable {𝕜 H W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]

/-- If `E` is a left inverse of `J` between Hilbert spaces, then the operator norm of `J`
times `‖E.adjoint u‖` bounds `‖u‖` from above. -/
theorem ContinuousLinearMap.norm_le_mul_norm_adjoint_apply_of_leftInverse (J : H →L[𝕜] W)
    {E : W →L[𝕜] H} (hJ : Function.LeftInverse E J) (u : H) : ‖u‖ ≤ ‖J‖ * ‖E.adjoint u‖ := by
  have hcomp : E ∘L J = ContinuousLinearMap.id 𝕜 H := ContinuousLinearMap.ext hJ
  calc
    ‖u‖ = ‖(J.adjoint ∘L E.adjoint) u‖ := by
      rw [← adjoint_comp, hcomp]
      simp only [adjoint_id, ContinuousLinearMap.id_apply]
    _ ≤ ‖J‖ * ‖E.adjoint u‖ := by
      simpa only [comp_apply, adjoint.norm_map] using J.adjoint.le_opNorm (E.adjoint u)
