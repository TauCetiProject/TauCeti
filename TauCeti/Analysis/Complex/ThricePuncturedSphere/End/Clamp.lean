/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.InnerProductSpace.Radial.Clamp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial clamps about the center of an end

A radial clamp `TauCeti.radialClamp c_q a b` about the center `c_q` of an end `q` of the
thrice-punctured sphere moves points along the rays from `c_q`, which are the lines of constant
angle of the end. So it sends the end lift at `z` to the end lift at the point of the same angle
on the circle whose radius is the clamped distance of `z` from the center
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift_of_endRadius_eq`): read
in the end coordinates, it changes the height alone. On the side of the circle of radius `a` where
it is constant along its rays it sends the end lift at `z` to the end lift at the point of the same
angle on the circle of radius `a`: for `a` the radius of the circle `s_q = h`, to the end lift at
`h + i Im z` (`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift`), and in real
coordinates the point `(s, t)` of the end to `(h, t)`
(`TauCeti.ThricePuncturedSphere.Puncture.realChart_radialClamp_realChart_cylindricalEndLift`).

The height to which the clamp moves the circle at the height `s` is the clamp height
`TauCeti.ThricePuncturedSphere.Puncture.clampHeight q a b s`, a smooth function of `s`
(`TauCeti.ThricePuncturedSphere.Puncture.contDiff_clampHeight`) lying between `h` and `s` when
`a` is the radius of the circle at the height `h`
(`TauCeti.ThricePuncturedSphere.Puncture.clampHeight_mem_uIcc`), at most `h` when the clamp is the
identity outside the circle at a lower height
(`TauCeti.ThricePuncturedSphere.Puncture.clampHeight_le`), and at least `h` when it is the identity
inside the circle at a greater height (`TauCeti.ThricePuncturedSphere.Puncture.le_clampHeight`): the
clamp sends the end lift at
`z` to the end lift at `clampHeight q a b (Re z) + i Im z`
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift_clampHeight`).

A radial clamp about the center `0` of the output end which pulls the outside of a circle of radius
`a > 1` onto it, and is the identity inside a circle of radius `b > 1`, keeps the thrice-punctured
sphere `ℂ ∖ {0, 1}` in itself
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_endCenter_inf_ne_zero_and_ne_one`).
-/

public section

open Real

namespace TauCeti.ThricePuncturedSphere.Puncture

variable {q : Puncture}

/-- **A radial clamp about the center of an end, on the end.** A radial clamp about the center of
an end `q` keeps the angle of the end and moves the end lift at `z` along its ray to the distance
`smoothLowerTruncation a b (endRadius (Re z))` from the center: to the end lift at `x + i Im z`
for any height `x` whose circle has that radius. -/
theorem radialClamp_cylindricalEndLift_of_endRadius_eq {a b x : ℝ} {z : ℂ}
    (hx : q.endRadius x = smoothLowerTruncation a b (q.endRadius z.re)) :
    radialClamp q.endCenter a b (q.cylindricalEndLift z) =
      q.cylindricalEndLift (x + z.im * Complex.I) := by
  have hr : smoothLowerTruncation a b (q.endRadius z.re) / q.endRadius z.re =
      Real.exp (2 * π * (z.re - x)) := by
    rw [← hx, div_eq_iff (q.endRadius_pos _).ne', endRadius_def, endRadius_def, mul_left_comm,
      ← Real.exp_add]
    ring_nf
  rw [radialClamp_def, radialRescale_apply, norm_cylindricalEndLift_sub_endCenter, hr]
  simp only [cylindricalEndLift_eq, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_exp,
    mul_left_comm _ q.endScale, ← Complex.exp_add]
  -- The exponents agree, since `z = Re z + i Im z`.
  congr 3
  push_cast
  linear_combination 2 * (π : ℂ) * Complex.re_add_im z

/-- **A radial clamp onto the circle `s_q = h` of an end.** A radial clamp about the center of an
end `q` to the radius of the circle `s_q = h` moves each point of the end lying on the side of that
circle where the clamp is constant along its ray onto the circle: the end lift at `z` goes to the
end lift at `h + i Im z`. -/
theorem radialClamp_cylindricalEndLift {h b : ℝ} {z : ℂ}
    (hz : (q.endRadius z.re - q.endRadius h) / (b - q.endRadius h) ≤ 0) :
    radialClamp q.endCenter (q.endRadius h) b (q.cylindricalEndLift z) =
      q.cylindricalEndLift (h + z.im * Complex.I) :=
  radialClamp_cylindricalEndLift_of_endRadius_eq (smoothLowerTruncation_of_div_nonpos hz).symm

/-- **A radial clamp onto the circle `s_q = h` of an end, in real coordinates.** It moves the point
`(s, t)` of the end `q`, on the side of that circle where the clamp is constant along its ray, onto
the point `(h, t)`. -/
theorem realChart_radialClamp_realChart_cylindricalEndLift {h b s : ℝ}
    (hs : (q.endRadius s - q.endRadius h) / (b - q.endRadius h) ≤ 0) (t : ℝ) :
    TauCeti.Complex.realChart (radialClamp q.endCenter (q.endRadius h) b)
        (TauCeti.Complex.realChart q.cylindricalEndLift (s, t)) =
      TauCeti.Complex.realChart q.cylindricalEndLift (h, t) := by
  rw [TauCeti.Complex.realChart_mk q.cylindricalEndLift s,
    TauCeti.Complex.realChart_mk _ h, TauCeti.Complex.realChart_apply,
    ContinuousLinearEquiv.symm_apply_apply, radialClamp_cylindricalEndLift (by simpa using hs)]
  simp

/-! ### The height to which a radial clamp moves a circle of an end -/

section ClampHeight

open Set
open scoped Interval

variable {a b : ℝ}

/-- The **clamp height**: the height of the circle of the end `q` onto which the radial clamp
`TauCeti.radialClamp c_q a b` moves the circle at the height `s`, the circle of radius
`smoothLowerTruncation a b (endRadius s)`. -/
noncomputable def clampHeight (q : Puncture) (a b s : ℝ) : ℝ :=
  -Real.log (smoothLowerTruncation a b (q.endRadius s) / ‖q.endScale‖) / (2 * π)

/-- For a positive level `a` the clamped radius is positive. -/
private theorem smoothLowerTruncation_endRadius_pos (ha : 0 < a) (s : ℝ) :
    0 < smoothLowerTruncation a b (q.endRadius s) :=
  (lt_min ha (q.endRadius_pos s)).trans_le (smoothLowerTruncation_mem_uIcc a b _).1

/-- For a positive level `a`, the circle at the clamp height has the clamped radius. -/
theorem endRadius_clampHeight (ha : 0 < a) (s : ℝ) :
    q.endRadius (q.clampHeight a b s) = smoothLowerTruncation a b (q.endRadius s) :=
  q.endRadius_neg_log_div (smoothLowerTruncation_endRadius_pos ha s)

/-- The clamp height is the height `y` whose circle has the clamped radius. -/
theorem clampHeight_eq_of_smoothLowerTruncation_eq (ha : 0 < a) {s y : ℝ}
    (hy : smoothLowerTruncation a b (q.endRadius s) = q.endRadius y) : q.clampHeight a b s = y :=
  q.strictAnti_endRadius.injective ((endRadius_clampHeight ha s).trans hy)

/-- The clamp onto the circle at the height `h` moves the height `s` between `h` and `s`. -/
theorem clampHeight_mem_uIcc {h : ℝ} (s : ℝ) : q.clampHeight (q.endRadius h) b s ∈ [[h, s]] := by
  have hx := endRadius_clampHeight (q := q) (b := b) (q.endRadius_pos h) s
  have hT := smoothLowerTruncation_mem_uIcc (q.endRadius h) b (q.endRadius s)
  rw [← hx, mem_uIcc, endRadius_le_endRadius_iff, endRadius_le_endRadius_iff,
    endRadius_le_endRadius_iff, endRadius_le_endRadius_iff] at hT
  rw [mem_uIcc]
  tauto

/-- For a positive level `a` the clamp height is a smooth function of the height. -/
theorem contDiff_clampHeight (ha : 0 < a) {n : ℕ∞} : ContDiff ℝ n (q.clampHeight a b) := by
  have hr : ContDiff ℝ n (q.endRadius) := by
    simp only [funext (endRadius_def q)]
    fun_prop
  exact ((((contDiff_smoothLowerTruncation a b).comp hr).div_const _).log fun s ↦
    (div_pos (smoothLowerTruncation_endRadius_pos ha s)
      (norm_pos_iff.2 q.endScale_ne_zero)).ne').neg.div_const _

/-- A clamp onto the circle at the height `h` which is the identity outside the circle at a lower
height `y` fixes the heights up to `y`. -/
theorem clampHeight_eq_self_of_le {h y s : ℝ} (hyh : y < h) (hs : s ≤ y) :
    q.clampHeight (q.endRadius h) (q.endRadius y) s = s :=
  clampHeight_eq_of_smoothLowerTruncation_eq (q.endRadius_pos _) (smoothLowerTruncation_of_right_le
    ((q.endRadius_lt_endRadius_iff).2 hyh) ((q.endRadius_le_endRadius_iff).2 hs))

/-- A clamp onto the circle at the height `h` which is the identity inside the circle at a greater
height `y` fixes the heights from `y` on. -/
theorem clampHeight_eq_self_of_ge {h y s : ℝ} (hhy : h < y) (hs : y ≤ s) :
    q.clampHeight (q.endRadius h) (q.endRadius y) s = s := by
  have hba := (q.endRadius_lt_endRadius_iff (x := y) (y := h)).2 hhy
  refine clampHeight_eq_of_smoothLowerTruncation_eq (q.endRadius_pos _)
    (smoothLowerTruncation_of_one_le_div ?_)
  rw [one_le_div_of_neg (sub_neg.2 hba)]
  linarith [(q.endRadius_le_endRadius_iff (x := s) (y := y)).2 hs]

/-- A clamp onto the circle at the height `h` which is the identity outside the circle at a lower
height `y` moves the heights from `h` on to `h`. -/
theorem clampHeight_eq_of_ge {h y s : ℝ} (hyh : y ≤ h) (hs : h ≤ s) :
    q.clampHeight (q.endRadius h) (q.endRadius y) s = h :=
  clampHeight_eq_of_smoothLowerTruncation_eq (q.endRadius_pos _) (smoothLowerTruncation_of_le_left
    ((q.endRadius_le_endRadius_iff).2 hyh) ((q.endRadius_le_endRadius_iff).2 hs))

/-- A clamp onto the circle at the height `h` which is the identity outside the circle at a lower
height `y` moves every height to a height at most `h`. -/
theorem clampHeight_le {h y : ℝ} (hyh : y ≤ h) (s : ℝ) :
    q.clampHeight (q.endRadius h) (q.endRadius y) s ≤ h := by
  rcases le_total h s with hs | hs
  · exact (clampHeight_eq_of_ge hyh hs).le
  · have hm := clampHeight_mem_uIcc (q := q) (h := h) (b := q.endRadius y) s
    rw [uIcc_of_ge hs] at hm
    exact hm.2

/-- A clamp onto the circle at the height `h` which is the identity inside the circle at a greater
height `y` moves the heights up to `h` to `h`. -/
theorem clampHeight_eq_of_le {h y s : ℝ} (hhy : h ≤ y) (hs : s ≤ h) :
    q.clampHeight (q.endRadius h) (q.endRadius y) s = h :=
  clampHeight_eq_of_smoothLowerTruncation_eq (q.endRadius_pos _)
    (smoothLowerTruncation_of_div_nonpos (div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 ((q.endRadius_le_endRadius_iff).2 hs))
      (sub_nonpos.2 ((q.endRadius_le_endRadius_iff).2 hhy))))

/-- A clamp onto the circle at the height `h` which is the identity inside the circle at a greater
height `y` moves every height to a height at least `h`. -/
theorem le_clampHeight {h y : ℝ} (hhy : h ≤ y) (s : ℝ) :
    h ≤ q.clampHeight (q.endRadius h) (q.endRadius y) s := by
  rcases le_total s h with hs | hs
  · exact (clampHeight_eq_of_le hhy hs).ge
  · have hm := clampHeight_mem_uIcc (q := q) (h := h) (b := q.endRadius y) s
    rw [uIcc_of_le hs] at hm
    exact hm.1

/-- **A radial clamp about the center of an end moves the end lift to the clamp height**: it sends
the end lift at `z` to the end lift at `clampHeight q a b (Re z) + i Im z`. -/
theorem radialClamp_cylindricalEndLift_clampHeight (ha : 0 < a) (z : ℂ) :
    radialClamp q.endCenter a b (q.cylindricalEndLift z) =
      q.cylindricalEndLift (q.clampHeight a b z.re + z.im * Complex.I) :=
  radialClamp_cylindricalEndLift_of_endRadius_eq (endRadius_clampHeight ha z.re)

end ClampHeight

/-- A radial clamp about the center `0` of the output end which pulls the outside of a circle of
radius `a` onto it and is the identity inside the circle of radius `b`, for `a > b > 1`, keeps the
points of the thrice-punctured sphere `ℂ ∖ {0, 1}` in it. -/
theorem radialClamp_endCenter_inf_ne_zero_and_ne_one {a b : ℝ} (hb : 1 < b) (hba : b < a)
    {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) :
    radialClamp inf.endCenter a b w ≠ 0 ∧ radialClamp inf.endCenter a b w ≠ 1 := by
  rw [endCenter_inf]
  rcases le_or_gt ‖w‖ b with h | h
  · rwa [radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by simpa using h))]
  · have hn := lt_norm_radialClamp_sub (c := (0 : ℂ)) hba (by simpa using h)
    rw [sub_zero] at hn
    exact ne_zero_and_ne_one_of_one_lt_norm (by linarith)

end TauCeti.ThricePuncturedSphere.Puncture
