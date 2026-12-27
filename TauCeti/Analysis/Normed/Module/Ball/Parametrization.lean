/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.Tactic.TypeStar

/-!
# Parametrizations into a closed unit ball

`ContinuousLinearEquiv.closedUnitBallParam` sends a point through
`ContinuousLinearEquiv.unitBallHomeomorph` and retracts the result into the closed unit ball.
`ContinuousLinearEquiv.closedUnitBallParam_apply` gives this formula on the whole space.
On the closed unit ball of the domain the parametrization agrees with the homeomorphism. It
preserves the open unit ball and the unit sphere there.
-/

public section

noncomputable section

open Metric Set TauCeti

namespace ContinuousLinearEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (L : E ≃L[ℝ] F)

/-- The unit-ball homeomorphism followed by radial retraction to the closed unit ball. -/
def closedUnitBallParam (x : E) : closedBall (0 : F) 1 :=
  radialRetractionToClosedBall zero_le_one (L.unitBallHomeomorph x)

/-- The value of the parametrization at any point is the radial retraction of its image under the
unit-ball homeomorphism. -/
theorem closedUnitBallParam_apply (x : E) :
    L.closedUnitBallParam x = radialRetractionToClosedBall zero_le_one (L.unitBallHomeomorph x) :=
  (rfl)

theorem continuous_closedUnitBallParam : Continuous L.closedUnitBallParam :=
  (continuous_radialRetractionToClosedBall zero_le_one).comp L.unitBallHomeomorph.continuous

/-- On the closed unit ball the parametrization agrees with the unit-ball homeomorphism. -/
theorem coe_closedUnitBallParam_of_mem_closedBall {x : E} (hx : x ∈ closedBall 0 1) :
    (L.closedUnitBallParam x : F) = L.unitBallHomeomorph x := by
  have h := L.norm_unitBallHomeomorph_le_one_iff.mpr (mem_closedBall_zero_iff.mp hx)
  exact congrArg ((↑) : closedBall (0 : F) 1 → F)
    (radialRetractionToClosedBall_of_norm_le zero_le_one h)

theorem norm_closedUnitBallParam_lt_one_of_mem_ball {x : E} (hx : x ∈ ball 0 1) :
    ‖(L.closedUnitBallParam x : F)‖ < 1 := by
  rw [L.coe_closedUnitBallParam_of_mem_closedBall (ball_subset_closedBall hx),
    L.norm_unitBallHomeomorph_lt_one_iff]
  exact mem_ball_zero_iff.mp hx

theorem norm_closedUnitBallParam_eq_one_of_mem_sphere {x : E} (hx : x ∈ sphere 0 1) :
    ‖(L.closedUnitBallParam x : F)‖ = 1 := by
  rw [L.coe_closedUnitBallParam_of_mem_closedBall (sphere_subset_closedBall hx),
    L.norm_unitBallHomeomorph_eq_one_iff]
  exact mem_sphere_zero_iff_norm.mp hx

theorem injOn_closedUnitBallParam : InjOn L.closedUnitBallParam (closedBall 0 1) := by
  intro x hx y hy h
  apply L.unitBallHomeomorph.injective
  rw [← L.coe_closedUnitBallParam_of_mem_closedBall hx,
    ← L.coe_closedUnitBallParam_of_mem_closedBall hy, h]

private theorem image_closedUnitBallParam_of_subset_closedBall {s : Set E}
    (hs : s ⊆ closedBall 0 1) :
    L.closedUnitBallParam '' s = Subtype.val ⁻¹' (L.unitBallHomeomorph '' s) := by
  rw [← Subtype.val_injective.preimage_image (L.closedUnitBallParam '' s), image_image]
  exact congrArg (preimage Subtype.val) <| image_congr fun _ hx ↦
    L.coe_closedUnitBallParam_of_mem_closedBall (hs hx)

@[simp]
theorem image_closedUnitBallParam_ball :
    L.closedUnitBallParam '' ball 0 1 = {y : closedBall (0 : F) 1 | ‖(y : F)‖ < 1} := by
  rw [L.image_closedUnitBallParam_of_subset_closedBall ball_subset_closedBall,
    L.image_unitBallHomeomorph_ball]
  exact Set.ext fun _ ↦ mem_ball_zero_iff

@[simp]
theorem image_closedUnitBallParam_closedBall : L.closedUnitBallParam '' closedBall 0 1 = univ := by
  rw [L.image_closedUnitBallParam_of_subset_closedBall Subset.rfl,
    L.image_unitBallHomeomorph_closedBall]
  exact eq_univ_of_forall fun y ↦ y.property

end ContinuousLinearEquiv
