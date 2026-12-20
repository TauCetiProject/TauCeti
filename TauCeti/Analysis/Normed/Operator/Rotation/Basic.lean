/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Fernique

/-!
# The group law of rotations of `E × E`

Mathlib's `ContinuousLinearMap.rotation θ` is the map
`(x, y) ↦ (cos θ • x + sin θ • y, -sin θ • x + cos θ • y)` of `E × E`. Rotations compose by adding
angles, the rotation by `0` is the identity, and the rotation by `-θ` undoes the rotation by `θ`.
The cancellation recovers the scaled coordinates from an image of the stabilization map
(`TauCeti.Analysis.Normed.Operator.Rotation.Stabilization`).

## Main results

* `ContinuousLinearMap.rotation_comp_rotation`: `(rotation α).comp (rotation β) =
  rotation (α + β)`.
* `ContinuousLinearMap.rotation_zero`: the rotation by `0` is the identity.
* `ContinuousLinearMap.rotation_neg_rotation_cancel_apply`: the rotation by `-θ` undoes the
  rotation by `θ`.
-/

public section

open Real

namespace ContinuousLinearMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotations compose by adding angles. -/
@[simp]
theorem rotation_comp_rotation (α β : ℝ) :
    (rotation α).comp (rotation β) = (rotation (α + β) : E × E →L[ℝ] E × E) := by
  ext p <;> simp only [comp_apply, rotation_apply, cos_add, sin_add] <;> module

/-- The rotation by `0` is the identity. -/
@[simp]
theorem rotation_zero : rotation (0 : ℝ) = ContinuousLinearMap.id ℝ (E × E) := by
  ext p <;> simp [rotation_apply]

/-- The rotation by `-θ` undoes the rotation by `θ`. -/
@[simp]
theorem rotation_neg_rotation_cancel_apply (θ : ℝ) (p : E × E) :
    rotation (-θ) (rotation θ p) = p := by
  rw [← comp_apply, rotation_comp_rotation, neg_add_cancel, rotation_zero, id_apply]

end ContinuousLinearMap
