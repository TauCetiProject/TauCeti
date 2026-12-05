/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.InnerProductSpace.Radial.Clamp

/-!
# Radial clamps about the center of an end

A radial clamp `TauCeti.radialClamp c_q a b` about the center `c_q` of an end `q` of the
thrice-punctured sphere moves points along the rays from `c_q`, which are the lines of constant
angle of the end. So on the side of the circle of radius `a` where it is constant along its rays it
sends the end lift at `z` to the end lift at the point of the same angle on the circle of radius
`a`: for `a` the radius of the circle `s_q = h`, to the end lift at `h + i Im z`
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift`).
-/

public section

open Real

namespace TauCeti.ThricePuncturedSphere.Puncture

variable {q : Puncture}

/-- **A radial clamp onto the circle `s_q = h` of an end.** A radial clamp about the center of an
end `q` to the radius of the circle `s_q = h` moves each point of the end lying on the side of that
circle where the clamp is constant along its ray onto the circle: the end lift at `z` goes to the
end lift at `h + i Im z`. -/
theorem radialClamp_cylindricalEndLift {h b : ℝ} {z : ℂ}
    (hz : (q.endRadius z.re - q.endRadius h) / (b - q.endRadius h) ≤ 0) :
    radialClamp q.endCenter (q.endRadius h) b (q.cylindricalEndLift z) =
      q.cylindricalEndLift (h + z.im * Complex.I) := by
  have hr : q.endRadius h / q.endRadius z.re = Real.exp (2 * π * (z.re - h)) := by
    rw [div_eq_iff (q.endRadius_pos _).ne', endRadius_def, endRadius_def, mul_left_comm,
      ← Real.exp_add]
    ring_nf
  rw [radialClamp_def, radialRescale_apply, norm_cylindricalEndLift_sub_endCenter_eq_endRadius,
    smoothLowerTruncation_of_div_nonpos hz, hr]
  simp only [cylindricalEndLift_eq, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_exp,
    mul_left_comm _ q.endScale, ← Complex.exp_add]
  -- The exponents agree, since `z = Re z + i Im z`.
  congr 3
  push_cast
  linear_combination 2 * (π : ℂ) * Complex.re_add_im z

end TauCeti.ThricePuncturedSphere.Puncture
