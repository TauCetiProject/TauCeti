/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Rotations of a circle in its angle parametrization

The rotation of the plane by the angle `θ` is multiplication by `Circle.exp θ = e^{iθ}`. It maps the
circle `circleMap 0 r` of radius `r` about `0` to itself and adds `θ` to the angle.

## Main results

* `Circle.exp_smul_circleMap_zero`: the rotation by `θ` moves the point at angle `β` to the point at
  angle `β + θ`.
* `Circle.exp_zpow_smul_circleMap_zero`: its `n`-th power moves the point at angle `β` to the point
  at angle `β + n θ`, for an integer `n`.
-/

public section

namespace Circle

/-- The rotation by the angle `θ` moves the point at angle `β` on a circle about `0` to the point at
angle `β + θ`. -/
theorem exp_smul_circleMap_zero (θ r β : ℝ) :
    Circle.exp θ • circleMap 0 r β = circleMap 0 r (β + θ) := by
  rw [Circle.smul_def, Circle.coe_exp, circleMap_zero, circleMap_zero, smul_eq_mul, mul_left_comm,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- The `n`-th power of the rotation by the angle `θ` moves the point at angle `β` on a circle about
`0` to the point at angle `β + n θ`. -/
theorem exp_zpow_smul_circleMap_zero (θ : ℝ) (n : ℤ) (r β : ℝ) :
    Circle.exp θ ^ n • circleMap 0 r β = circleMap 0 r (β + n * θ) := by
  rw [← Circle.exp_zsmul, exp_smul_circleMap_zero, zsmul_eq_mul]

end Circle
