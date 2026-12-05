/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Plumbing
public import TauCeti.Analysis.InnerProductSpace.Radial.Clamp

/-!
# Radial clamps about the center of an end of the plumbed sphere

A radial clamp `TauCeti.radialClamp c_q a b` about the center `c_q` of an end `q` of the
thrice-punctured sphere moves points along the rays from `c_q`, which are the lines of constant
angle of the end. So on the side of the circle of radius `a` where it is constant along its rays it
sends the end lift at `z` to the end lift at the point of the same angle on the circle of radius
`a`: for `a` the radius of the circle `s_q = h`, to the end lift at `h + i Im z`
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift`).

For a finite end `q`, the circles `s_q = h` with `h ≥ L - 1` enclose the extra puncture `ψ(1)` of
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, `ψ` the plumbing map
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap`). A radial clamp about `c_q` which pushes
the disc inside such a circle onto it, and is the identity outside a circle of radius less than
`1/2`, carries the receiving pair of pants `ℂ ∖ {0, 1}` into the plumbed sphere
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_mem_plumbedSphere`); the plumbing map followed
by a radial clamp which pulls the outside of a circle of radius less than `1/2` onto it, and is the
identity inside such a circle, carries the inserted pair of pants into the plumbed sphere
(`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_plumbingMap_mem_plumbedSphere`). These clamps
turn maps of the plumbed sphere into maps of the two pairs of pants.
-/

public section

open Set Real

namespace TauCeti.ThricePuncturedSphere.Puncture

variable {q : Puncture} {L : ℝ}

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

/-- **A radial clamp onto a circle about a finite end keeps the receiving pair of pants in the
plumbed sphere.** Let `q` be a finite end and `a < b < 1/2` radii with `a` at least the radius of
the circle `s_q = L - 1`, which encloses `ψ(1)`. The radial clamp about the center `c_q` which
pushes the disc of radius `a` onto its boundary circle and is the identity outside the circle of
radius `b` sends every point of `ℂ ∖ {0, 1}` into the plumbed four-punctured sphere
`ℂ ∖ {0, 1, ψ(1)}`. -/
theorem radialClamp_mem_plumbedSphere (hq : q ≠ inf) {a b : ℝ}
    (ha : q.endRadius (L - 1) ≤ a) (hab : a < b) (hb : b < 1 / 2) {w : ℂ}
    (hw : w ≠ 0 ∧ w ≠ 1) :
    (radialClamp q.endCenter a b w ≠ 0 ∧ radialClamp q.endCenter a b w ≠ 1) ∧
      radialClamp q.endCenter a b w ≠ q.plumbingMap L 1 := by
  have hwc : w ≠ q.endCenter := ne_endCenter hw q
  have hpos₀ := (q.endRadius_pos (L - 1)).trans_le ha
  rw [endRadius_of_ne_inf hq] at ha
  rcases le_or_gt b ‖w - q.endCenter‖ with h | h
  · rw [radialClamp_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr hw) (by linarith)
  · -- Inside the circle of radius `b` the clamp lands between the two circles: at least the
    -- radius `a`, and below `b`, as the point is.
    have hg := uIcc_of_le hab.le ▸ smoothLowerTruncation_mem_uIcc_of_div_le_one
      ((div_le_one (by linarith)).2 (by linarith) :
        (‖w - q.endCenter‖ - a) / (b - a) ≤ 1)
    have hhigh : smoothLowerTruncation a b ‖w - q.endCenter‖ < b :=
      smoothLowerTruncation_lt_of_lt hab h
    have hpos : 0 < smoothLowerTruncation a b ‖w - q.endCenter‖ := hpos₀.trans_le hg.1
    have hn := norm_radialClamp_sub_of_pos hwc hpos
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr
      (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq (radialClamp_ne_of_pos hwc hpos) (by
        rw [hn]; linarith))) (by rw [hn]; linarith [hg.1])

/-- **A radial clamp onto a circle about a finite end keeps the plumbed-in pair of pants in the
plumbed sphere.** Let `q` be a finite end and `b < a < 1/2` radii with `b` at least the radius of
the circle `s_q = L - 1`, which encloses `ψ(1)`. The plumbing map `ψ` followed by the radial clamp
about the center `c_q` which pulls the outside of the circle of radius `a` onto that circle and is
the identity inside the circle of radius `b` sends every point of `ℂ ∖ {0, 1}` into the plumbed
four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`. -/
theorem radialClamp_plumbingMap_mem_plumbedSphere (hq : q ≠ inf) {a b : ℝ}
    (hb : q.endRadius (L - 1) ≤ b) (hba : b < a) (ha : a < 1 / 2) {w : ℂ}
    (hw : w ≠ 0 ∧ w ≠ 1) :
    (radialClamp q.endCenter a b (q.plumbingMap L w) ≠ 0 ∧
      radialClamp q.endCenter a b (q.plumbingMap L w) ≠ 1) ∧
      radialClamp q.endCenter a b (q.plumbingMap L w) ≠ q.plumbingMap L 1 := by
  have hpc := q.plumbingMap_ne_endCenter L hw.1
  have hpos₀ := (q.endRadius_pos (L - 1)).trans_le hb
  rw [endRadius_of_ne_inf hq] at hb
  set ρ := ‖q.plumbingMap L w - q.endCenter‖
  rcases le_or_gt ρ b with h | h
  · rw [radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))]
    exact ⟨ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq hpc (by linarith),
      fun h1 ↦ hw.2 (q.plumbingMap_injective L h1)⟩
  · -- Outside the circle of radius `b` the clamp lands between the two circles: at most `a`,
    -- and beyond `b`, as it lies between `a` and `ρ`.
    have hg := uIcc_of_ge hba.le ▸ smoothLowerTruncation_mem_uIcc_of_div_le_one
      ((div_le_one_of_neg (by linarith)).2 (by linarith) : (ρ - a) / (b - a) ≤ 1)
    have hlow : b < smoothLowerTruncation a b ρ :=
      (lt_min hba h).trans_le (smoothLowerTruncation_mem_uIcc _ _ _).1
    have hpos : 0 < smoothLowerTruncation a b ρ := hpos₀.trans hlow
    have hn := norm_radialClamp_sub_of_pos hpc hpos
    exact mem_plumbedSphere_of_le_norm_sub_endCenter (.inr
      (ne_zero_and_ne_one_of_norm_sub_endCenter_lt hq (radialClamp_ne_of_pos hpc hpos)
        (by rw [hn]; linarith [hg.2]))) (by rw [hn]; linarith)

end TauCeti.ThricePuncturedSphere.Puncture
