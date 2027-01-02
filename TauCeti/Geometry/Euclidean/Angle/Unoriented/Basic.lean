/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# The angle between unit vectors

For unit vectors `x` and `y` of a real inner product space, the unoriented angle `∠ x y` is
`arccos ⟪x, y⟫`: the normalising factor `‖x‖ * ‖y‖` in the definition of the angle is `1`. The
file also records that the angle with a fixed vector is continuous away from `0`, and splits the
norm of `x + c • y` into the parts orthogonal and parallel to `y`.

## Main results

* `InnerProductGeometry.angle_eq_arccos_inner_of_norm_eq_one`: the angle between unit vectors is
  the arccosine of their inner product.
* `InnerProductGeometry.continuousAt_angle_left`: the angle with a fixed vector is continuous at
  every nonzero vector.
* `InnerProductGeometry.norm_add_smul_sq`:
  `‖x + c • y‖ ^ 2 = (‖x‖ sin ∠ x y) ^ 2 + (c * ‖y‖ + ‖x‖ cos ∠ x y) ^ 2`.
-/

public section

namespace InnerProductGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The angle between unit vectors `x` and `y` is `arccos ⟪x, y⟫`. This is the inverse of
`InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one`. -/
theorem angle_eq_arccos_inner_of_norm_eq_one {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = Real.arccos (inner ℝ x y) := by
  rw [inner_eq_cos_angle_of_norm_eq_one hx hy,
    Real.arccos_cos (angle_nonneg x y) (angle_le_pi x y)]

/-- The angle with a fixed vector `y` is continuous at every nonzero vector. For `y = 0` the angle
is the constant `π / 2`. -/
theorem continuousAt_angle_left {x : V} (y : V) (hx : x ≠ 0) :
    ContinuousAt (fun z : V => angle z y) x := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa only [angle_zero_right] using continuousAt_const
  · exact (continuousAt_angle (x := (x, y)) hx hy).comp (f := fun z : V => (z, y)) (by fun_prop)

/-- The square of the norm of `x + c • y`, split into the parts orthogonal and parallel to `y`. -/
theorem norm_add_smul_sq (x y : V) (c : ℝ) : ‖x + c • y‖ ^ 2 =
    (‖x‖ * Real.sin (angle x y)) ^ 2 + (c * ‖y‖ + ‖x‖ * Real.cos (angle x y)) ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, ← cos_angle_mul_norm_mul_norm, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sin_sq]
  ring

end InnerProductGeometry
