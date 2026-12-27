/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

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
* `Complex.exists_arg_sub_arg_neg_eq`: for `u, w ≠ 0`, `arg u - arg (-w)` is `±angle u w` up to an
  odd multiple of `π`.
* `Complex.im_exp_neg_mul_mul_ofReal_mul_exp`: `(exp (-θ I) * (r * exp (θ I))).im = 0`.
* `Complex.im_exp_neg_mul_mul_sub`: the height of a horizontal step `y - x` (`x.im = y.im`) rotated
  by `exp (-θ * I)` is its signed length `(y - x).re` times `sin (-θ)`.
* `Complex.angle_ofReal_mul_mul_exp_mul_I`: for `u ≠ 0` and `|t| ≤ π`, the angle
  between `r * (u * exp (t * I))`, `r > 0`, and `u` is `|t|`.
* `Complex.norm_mul_mul_exp_arg_div_mul_I`: polar coordinates about a unit direction `u`,
  `‖w‖ * (u * exp (arg (w / u) * I)) = w`.
* `Complex.eq_add_norm_mul_exp_arg`, `Complex.arg_add_mul_exp_sub_div`,
  `Complex.norm_add_mul_exp_sub`, `Complex.add_mul_exp_mem_ball`: polar coordinates about a point
  `v` and a unit direction `u`, with the angle as an element `Circle.exp β` of the circle.
* `Complex.exists_eq_norm_mul_exp_half`: polar coordinates of `a ≠ 0` and `b` about the bisector
  of their directions.
* `Complex.frequently_lt_angle`: a direction at an angle in `(0, π)` from `u ≠ 0` is arbitrarily
  close to directions at a larger angle from `u`.
* `Complex.eq_or_eq_neg_of_angle_eq`: if `u * exp (t * I)` and `u * exp (-t * I)`, with
  `sin t ≠ 0`, are at the same angle from the unit direction `v`, then `v = ±u`.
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

open scoped Real in
/-- The difference of the arguments of `u` and `-w` is the angle between `u` and `w`, up to sign and
up to an odd multiple of `π`. -/
theorem exists_arg_sub_arg_neg_eq {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ k : ℤ, arg u - arg (-w) = InnerProductGeometry.angle u w + (2 * k + 1) * π ∨
      arg u - arg (-w) = -InnerProductGeometry.angle u w + (2 * k + 1) * π := by
  have h : ((arg u - arg (-w) : ℝ) : Real.Angle) = ((arg (u / w) - π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, arg_neg_coe_angle hw, arg_div_coe_angle hu hw,
      sub_add_eq_sub_sub]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  refine ⟨k - 1, ?_⟩
  rw [angle_eq_abs_arg hu hw]
  push_cast
  rcases abs_choice (arg (u / w)) with h | h <;> rw [h]
  · exact .inl (by linarith)
  · exact .inr (by linarith)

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
/-- The angle between a positive multiple of `u * exp (t * I)` and a nonzero `u` is `|t|`, for
`|t| ≤ π`. -/
theorem angle_ofReal_mul_mul_exp_mul_I {u : ℂ} (hu : u ≠ 0) {r t : ℝ} (hr : 0 < r)
    (ht : |t| ≤ π) :
    InnerProductGeometry.angle ((r : ℂ) * (u * Complex.exp (t * Complex.I))) u = |t| := by
  rw [← Complex.real_smul, InnerProductGeometry.angle_smul_left_of_pos _ _ hr]
  rcases eq_or_ne t (-π) with rfl | hπ
  · simp [Complex.exp_neg, InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self hu]
  · have ht' := abs_le.1 ht
    rw [angle_eq_abs_arg (mul_ne_zero hu (Complex.exp_ne_zero _)) hu,
      mul_div_cancel_left₀ _ hu, arg_exp_mul_I,
      (toIocMod_eq_self _).2 (by constructor <;> [exact lt_of_le_of_ne ht'.1 hπ.symm; linarith])]

/-- **Polar coordinates about a unit direction** `u`: `‖w‖ * (u * exp (arg (w / u) * I)) = w`. -/
theorem norm_mul_mul_exp_arg_div_mul_I (w : ℂ) (u : Circle) :
    (‖w‖ : ℂ) * (u * Complex.exp ((w / u).arg * Complex.I)) = w := by
  have h := norm_mul_exp_arg_mul_I (w / u)
  rw [norm_div, Circle.norm_coe, div_one] at h
  rw [mul_left_comm, h, mul_div_cancel₀ _ u.coe_ne_zero]

/-- Polar coordinates about `0`, with the angle as an element of the circle. -/
theorem eq_norm_mul_exp_arg (ζ : ℂ) : ζ = ‖ζ‖ * Circle.exp ζ.arg := by
  rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]

/-- A point `z` has polar coordinates `r = ‖z - v‖` and `β = arg ((z - v) / u)` about `v`, with
respect to the direction `u`. -/
theorem eq_add_norm_mul_exp_arg (v z : ℂ) (u : Circle) :
    z = v + ‖z - v‖ * (u * Circle.exp ((z - v) / u).arg : Circle) := by
  rw [Circle.coe_mul, Circle.coe_exp, norm_mul_mul_exp_arg_div_mul_I, add_sub_cancel]

open scoped Real in
/-- The angle of the point with polar coordinates `r > 0` and `β ∈ (-π, π]` about `v`, with respect
to the direction `u`, is `β`. -/
theorem arg_add_mul_exp_sub_div (v : ℂ) (u : Circle) {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Set.Ioc (-π) π) :
    ((v + r * (u * Circle.exp β : Circle) - v) / u).arg = β := by
  rw [add_sub_cancel_left, Circle.coe_mul, mul_left_comm, mul_div_cancel_left₀ _ u.coe_ne_zero,
    arg_ofReal_mul hr, Circle.arg_exp hβ.1 hβ.2]

/-- The point with polar coordinates `r ≥ 0` and `β` about `v`, with respect to the direction `u`,
has distance `r` from `v`. -/
theorem norm_add_mul_exp_sub (v : ℂ) (u : Circle) {r : ℝ} (hr : 0 ≤ r) (β : ℝ) :
    ‖v + r * (u * Circle.exp β : Circle) - v‖ = r := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_of_nonneg hr]

/-- The point with polar coordinates `0 ≤ r < ρ` and `β` about `v`, with respect to the direction
`u`, lies in the disc of radius `ρ` about `v`. -/
theorem add_mul_exp_mem_ball (v : ℂ) (u : Circle) {r ρ : ℝ} (hr : r ∈ Set.Ico 0 ρ) (β : ℝ) :
    v + r * (u * Circle.exp β : Circle) ∈ Metric.ball v ρ := by
  rw [mem_ball_iff_norm, norm_add_mul_exp_sub v u hr.1]
  exact hr.2

/-- The point with polar coordinates `r ≠ 0` and `β` about `v`, with respect to the direction `u`,
is not `v`. -/
theorem add_mul_exp_ne (v : ℂ) (u : Circle) {r : ℝ} (hr : r ≠ 0) (β : ℝ) :
    v + r * (u * Circle.exp β : Circle) ≠ v := by
  rw [Ne, add_eq_left]
  exact mul_ne_zero (ofReal_ne_zero.2 hr) (Circle.coe_ne_zero _)

/-- **Polar coordinates of two complex numbers centred on the bisector of their directions**: for
`a ≠ 0` there is a unit direction `m` with `a = ‖a‖ * (m * exp (-(t / 2) * I))` and
`b = ‖b‖ * (m * exp ((t / 2) * I))`, where `t = arg (b / a)` is the oriented angle from `a` to
`b`. -/
theorem exists_eq_norm_mul_exp_half {a b : ℂ} (ha : a ≠ 0) :
    ∃ m : Circle, a = (‖a‖ : ℂ) * (m * exp ((-((b / a).arg / 2) : ℝ) * I)) ∧
      b = (‖b‖ : ℂ) * (m * exp (((b / a).arg / 2 : ℝ) * I)) := by
  set t := (b / a).arg
  have hba : b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * exp (t * I)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (b / a)
    rw [norm_div] at h
    rw [mul_left_comm, h, mul_div_cancel₀ _ ha]
  refine ⟨Circle.exp (a.arg + t / 2), ?_, ?_⟩
  · rw [Circle.coe_exp, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_neg_cancel_right,
      Complex.norm_mul_exp_arg_mul_I]
  · have ha0 : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
    have h : a * exp (t * I) =
        ‖a‖ * (Circle.exp (a.arg + t / 2) * exp ((t / 2 : ℝ) * I)) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I a]
      rw [Circle.coe_exp, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h, ofReal_div, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ ha0] at hba
    exact hba

open InnerProductGeometry Filter Topology in
open scoped Real in
/-- **A direction at an angle strictly between `0` and `π` from `u ≠ 0` can be turned away from
`u`**: arbitrarily close to `w` there are directions at a larger angle from `u`. -/
theorem frequently_lt_angle {w u : ℂ} (hw : w ≠ 0) (hu : u ≠ 0) (h0 : 0 < angle w u)
    (hπ : angle w u < π) : ∃ᶠ w' in 𝓝 w, angle w u < angle w' u := by
  -- Replace `u` by the unit direction `u / ‖u‖`, which has the same angles.
  obtain ⟨v, hv⟩ : ∃ v : Circle, ∀ z : ℂ, angle z u = angle z (v : ℂ) :=
    ⟨Circle.exp u.arg, fun z => by
      rw [Circle.coe_exp, ← angle_smul_right_of_pos z (exp (u.arg * I)) (norm_pos_iff.2 hu),
        Complex.real_smul, norm_mul_exp_arg_mul_I]⟩
  simp only [hv] at h0 hπ ⊢
  set θ := (w / v).arg
  have hθ : angle w (v : ℂ) = |θ| := angle_eq_abs_arg hw v.coe_ne_zero
  rw [hθ] at h0 hπ ⊢
  have hT : Tendsto (fun t : ℝ => (‖w‖ : ℂ) * (v * exp ((θ * (1 + t) : ℝ) * I))) (𝓝[>] 0) (𝓝 w) :=
    ((by fun_prop : Continuous fun t : ℝ => (‖w‖ : ℂ) * (v * exp ((θ * (1 + t) : ℝ) * I))).tendsto'
      0 w (by simpa using norm_mul_mul_exp_arg_div_mul_I w v)).mono_left nhdsWithin_le_nhds
  refine hT.frequently (Eventually.frequently ?_)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, |θ| * (1 + t) < π :=
    (((by fun_prop : Continuous fun t : ℝ => |θ| * (1 + t)).tendsto' 0 |θ| (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hπ
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have habs : |θ * (1 + t)| = |θ| * (1 + t) := by rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + t)]
  rw [angle_ofReal_mul_mul_exp_mul_I v.coe_ne_zero (norm_pos_iff.2 hw) (habs ▸ ht.le), habs]
  nlinarith

open InnerProductGeometry in
/-- If the two unit directions `u * exp (± i t)`, for `sin t ≠ 0`, are at the same angle from a
unit direction `v`, then `v = u` or `v = -u`. -/
theorem eq_or_eq_neg_of_angle_eq {u v : Circle} {t : ℝ} (ht : Real.sin t ≠ 0)
    (h : angle ((u : ℂ) * exp (t * I)) (v : ℂ) = angle ((u : ℂ) * exp ((-t : ℝ) * I)) (v : ℂ)) :
    v = u ∨ v = -u := by
  -- The two directions are at the same angle from `v`, so `u / v` is real.
  have hre (t : ℝ) : Real.cos (angle ((u : ℂ) * exp (t * I)) (v : ℂ)) =
      ((u : ℂ) * starRingEnd ℂ v).re * Real.cos t -
        ((u : ℂ) * starRingEnd ℂ v).im * Real.sin t := by
    have hnorm : ‖(u : ℂ) * exp (t * I)‖ = 1 := by simp
    rw [cos_angle, hnorm, Circle.norm_coe, one_mul, div_one, Complex.inner]
    simp only [map_mul, mul_re, mul_im, conj_re, conj_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  have him : ((u : ℂ) * starRingEnd ℂ v).im = 0 := by
    have h₃ := (hre t).symm.trans ((congrArg Real.cos h).trans (hre (-t)))
    rw [Real.cos_neg, Real.sin_neg] at h₃
    have : ((u : ℂ) * starRingEnd ℂ v).im * Real.sin t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right ht
  have hcoe : ((u / v : Circle) : ℂ) = (u : ℂ) * starRingEnd ℂ v := by
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hnorm := Circle.normSq_coe (u / v)
  rw [Complex.normSq_apply, hcoe, him, mul_zero, add_zero] at hnorm
  rcases mul_self_eq_one_iff.1 hnorm with h₃ | h₃
  · refine .inl (div_eq_one.1 (Circle.ext ?_)).symm
    exact hcoe.trans (Complex.ext (by simpa using h₃) (by simpa using him))
  · have h₄ : ((u / v : Circle) : ℂ) = -1 :=
      hcoe.trans (Complex.ext (by simpa using h₃) (by simpa using him))
    rw [Circle.coe_div, div_eq_iff v.coe_ne_zero] at h₄
    exact .inr (Circle.ext (by rw [Circle.coe_neg, h₄]; ring))

end Complex
