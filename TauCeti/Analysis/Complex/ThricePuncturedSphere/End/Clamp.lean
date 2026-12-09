/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.InnerProductSpace.Radial.Clamp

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
