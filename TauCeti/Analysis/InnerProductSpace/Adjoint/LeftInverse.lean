/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Norm bounds for adjoints of left inverses

A bounded right inverse gives a lower norm bound for the adjoint of a map between Hilbert spaces.
This supplies the lower quadratic-form bound for the product of the map with its adjoint when
the right inverse is a contraction. For the same reason the Gram operators `J.adjoint ∘L J` of an
operator `J` with a bounded left inverse `E`, and `E ∘L E.adjoint` of the left inverse, are
invertible.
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

/-- If `J` is an operator between Hilbert spaces with a bounded left inverse `E`, then
`J.adjoint ∘L J` is invertible. The spaces may be infinite-dimensional, where injectivity of `J`
does not suffice. -/
theorem ContinuousLinearMap.isUnit_adjoint_comp_self_of_leftInverse {J : H →L[𝕜] W}
    {E : W →L[𝕜] H} (hJ : Function.LeftInverse E J) : IsUnit (J.adjoint ∘L J) := by
  refine isUnit_of_coercive _ (c := ((‖E‖ + 1) ^ 2)⁻¹) (by positivity) fun x ↦ ?_
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, inv_mul_le_iff₀ (by positivity),
    ← mul_pow]
  gcongr
  calc ‖x‖ = ‖E (J x)‖ := by rw [hJ x]
    _ ≤ ‖E‖ * ‖J x‖ := E.le_opNorm _
    _ ≤ (‖E‖ + 1) * ‖J x‖ := by gcongr; linarith

/-- If `E` is an operator between Hilbert spaces with a bounded right inverse `J`, then
`E ∘L E.adjoint` is invertible. -/
theorem ContinuousLinearMap.isUnit_comp_adjoint_self_of_leftInverse {J : H →L[𝕜] W}
    {E : W →L[𝕜] H} (hJ : Function.LeftInverse E J) : IsUnit (E ∘L E.adjoint) := by
  have h : Function.LeftInverse J.adjoint E.adjoint := DFunLike.congr_fun
    (show J.adjoint ∘L E.adjoint = .id 𝕜 H by
      rw [← adjoint_comp, show E ∘L J = .id 𝕜 H from ContinuousLinearMap.ext hJ, adjoint_id])
  simpa only [adjoint_adjoint] using isUnit_adjoint_comp_self_of_leftInverse h
