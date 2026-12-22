/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle

/-!
# The angle between `a` and `a * w`, and a rotation identity

For a nonzero complex number `a`, the unoriented angle between `a` and `a * w` is
`arccos (Re w / |w|)` (`Complex.angle_self_mul_right`); for `w` in the open upper half-plane this
is the argument of `w`. The file also records rotation identities for `exp (-θ I)`: the height of
a rotated real multiple of `exp (ψ I)` (`Complex.im_exp_neg_mul_mul_ofReal_mul_exp_eq_mul_sin`),
which is `0` for `ψ = θ` (`Complex.im_exp_neg_mul_mul_ofReal_mul_exp`), and the height of a
horizontal step (`Complex.im_exp_neg_mul_mul_sub`).

## Main results

* `Complex.angle_self_mul_right`: `angle a (a * w) = arccos (w.re / ‖w‖)` for `a ≠ 0`.
* `Complex.angle_ofReal_of_im_pos`: the angle from an upper-half-plane point to a positive real
  number equals the argument of the point.
* `Complex.im_exp_neg_mul_mul_ofReal_mul_exp_eq_mul_sin`:
  `(exp (-θ I) * (r * exp (ψ I))).im = r * sin (ψ - θ)`.
* `Complex.im_exp_neg_mul_mul_ofReal_mul_exp`: `(exp (-θ I) * (r * exp (θ I))).im = 0`.
* `Complex.im_exp_neg_mul_mul_sub`: the height of a horizontal step `y - x` (`x.im = y.im`) rotated
  by `exp (-θ * I)` is its signed length `(y - x).re` times `sin (-θ)`.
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

/-- Rotating `r * exp (ψ I)`, for real `r`, by `exp (-θ I)` gives a number with imaginary part
`r * sin (ψ - θ)`. -/
theorem im_exp_neg_mul_mul_ofReal_mul_exp_eq_mul_sin (θ ψ r : ℝ) :
    (Complex.exp (-θ * Complex.I) * ((r : ℂ) * Complex.exp (ψ * Complex.I))).im =
      r * Real.sin (ψ - θ) := by
  have h : Complex.exp (-θ * Complex.I) * Complex.exp (ψ * Complex.I) =
      Complex.exp ((ψ - θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, neg_add_eq_sub, Complex.ofReal_sub]
  rw [mul_left_comm, h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Rotating a real multiple of `exp (θ I)` by `exp (-θ I)` gives a real number. -/
theorem im_exp_neg_mul_mul_ofReal_mul_exp (θ r : ℝ) :
    (Complex.exp (-θ * Complex.I) * ((r : ℂ) * Complex.exp (θ * Complex.I))).im = 0 := by
  rw [im_exp_neg_mul_mul_ofReal_mul_exp_eq_mul_sin, sub_self, Real.sin_zero, mul_zero]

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

end Complex
