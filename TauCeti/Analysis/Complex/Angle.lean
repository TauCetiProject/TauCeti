/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Circle

/-!
# The angle between `a` and `a * w`, rotation identities, and polar coordinates about a direction

For a nonzero complex number `a`, the unoriented angle between `a` and `a * w` is
`arccos (Re w / |w|)` (`Complex.angle_self_mul_right`); for `w` in the open upper half-plane this
is the argument of `w`. The file also records two rotation identities for `exp (-θ I)`: the
rotation of a real multiple of `exp (θ I)` (`Complex.im_exp_neg_mul_mul_ofReal_mul_exp`), and the
height of a horizontal step (`Complex.im_exp_neg_mul_mul_sub`).

## Main results

* `Complex.angle_self_mul_right`: `angle a (a * w) = arccos (w.re / ‖w‖)` for `a ≠ 0`.
* `Complex.angle_ofReal_of_im_pos`: the angle from an upper-half-plane point to a positive real
  number equals the argument of the point.
* `Complex.im_exp_neg_mul_mul_ofReal_mul_exp`: `(exp (-θ I) * (r * exp (θ I))).im = 0`.
* `Complex.im_exp_neg_mul_mul_sub`: the height of a horizontal step `y - x` (`x.im = y.im`) rotated
  by `exp (-θ * I)` is its signed length `(y - x).re` times `sin (-θ)`.
* `Complex.angle_ofReal_mul_mul_exp_mul_I`: for a unit vector `u` and `t ∈ (-π, π]`, the angle
  between `r * (u * exp (t * I))`, `r > 0`, and `u` is `|t|`.
* `Complex.norm_mul_mul_exp_arg_div_mul_I`: polar coordinates about a unit direction `u`,
  `‖w‖ * (u * exp (arg (w / u) * I)) = w`.
-/

public section

namespace Complex

/-- For `a ≠ 0`, the angle between `a` and `a * w` is `arccos (Re w / |w|)`; for `w` in the upper
half-plane this is the argument of `w`. -/
theorem angle_self_mul_right {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    InnerProductGeometry.angle a (a * w) = Real.arccos (w.re / ‖w‖) := by
  simpa [InnerProductGeometry.angle] using angle_mul_left ha 1 w

/-- In the open upper half-plane, the unoriented angle to a positive real number equals the
argument. -/
theorem angle_ofReal_of_im_pos {z : ℂ} {r : ℝ} (hz : 0 < z.im) (hr : 0 < r) :
    InnerProductGeometry.angle z (r : ℂ) = z.arg := by
  have hz₀ : z ≠ 0 := fun h ↦ hz.ne' ((congrArg Complex.im h).trans zero_im)
  rw [angle_eq_abs_arg hz₀ (ofReal_ne_zero.mpr hr.ne'), arg_div_ofReal _ hr,
    abs_of_nonneg (arg_nonneg_iff.mpr hz.le)]

/-- Rotating a real multiple of `exp (θ I)` by `exp (-θ I)` gives a real number. -/
theorem im_exp_neg_mul_mul_ofReal_mul_exp (θ r : ℝ) :
    (Complex.exp (-θ * Complex.I) * ((r : ℂ) * Complex.exp (θ * Complex.I))).im = 0 := by
  rw [mul_left_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one,
    Complex.ofReal_im]

/-- **A horizontal step, rotated by `-θ`, has height `r * sin (-θ)`.**  If `x` and `y` have the same
imaginary part, then after multiplying `y - x` by `exp (-θ * I)` its imaginary part is the signed
length `(y - x).re` times `sin (-θ)`. -/
lemma im_exp_neg_mul_mul_sub (θ : ℝ) {x y : ℂ} (hxy : x.im = y.im) :
    (Complex.exp (-θ * Complex.I) * (y - x)).im = (y - x).re * Real.sin (-θ) := by
  have hu : (Complex.exp (-θ * Complex.I)).im = Real.sin (-θ) := by
    have h := Complex.exp_ofReal_mul_I_im (-θ)
    push_cast at h
    exact h
  simp only [Complex.mul_im, Complex.sub_im, hxy, hu, sub_self, mul_zero, zero_add]
  ring

open scoped Real in
/-- The angle between a positive multiple of `u * exp (t * I)` and the unit vector `u` is `|t|`, for
`t ∈ (-π, π]`. -/
theorem angle_ofReal_mul_mul_exp_mul_I (u : Circle) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Set.Ioc (-π) π) :
    InnerProductGeometry.angle ((r : ℂ) * (u * Complex.exp (t * Complex.I))) (u : ℂ) = |t| := by
  rw [← Complex.real_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    angle_eq_abs_arg (mul_ne_zero u.coe_ne_zero (Complex.exp_ne_zero _)) u.coe_ne_zero,
    mul_div_cancel_left₀ _ u.coe_ne_zero, arg_exp_mul_I,
    (toIocMod_eq_self _).2 (by convert ht using 2; ring)]

/-- **Polar coordinates about a unit direction** `u`: `‖w‖ * (u * exp (arg (w / u) * I)) = w`. -/
theorem norm_mul_mul_exp_arg_div_mul_I (w : ℂ) (u : Circle) :
    (‖w‖ : ℂ) * (u * Complex.exp ((w / u).arg * Complex.I)) = w := by
  have h := norm_mul_exp_arg_mul_I (w / u)
  rw [norm_div, Circle.norm_coe, div_one] at h
  rw [mul_left_comm, h, mul_div_cancel₀ _ u.coe_ne_zero]

end Complex
