/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
public import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation

/-!
# Smooth radial clamps

For radii `a ≠ b`, the smooth lower truncation `TauCeti.smoothLowerTruncation a b` is the smooth
function `r ↦ a + β ((r - a) / (b - a)) (r - a)`, `β` the smooth transition `Real.smoothTransition`.
It is `r` once `r` lies beyond `b` on the side away from `a`, it is `a` once `r` lies on the side of
`a`, and it always lies between `a` and `r`.

The **radial clamp** `TauCeti.radialClamp c a b` about a point `c` of a real normed space moves each
point `x ≠ c` along its ray from `c` to the distance `smoothLowerTruncation a b ‖x - c‖`: it is the
radial rescaling `TauCeti.radialRescale` about `c` with profile
`r ↦ smoothLowerTruncation a b r / r`. For `a < b` it pushes the ball of radius `a` about `c` onto
its boundary sphere and is the identity outside the ball of radius `b`; for `b < a` it pulls
everything outside the sphere of radius `a` onto that sphere and is the identity inside the ball of
radius `b`. In a real inner product space it is smooth away from `c`
(`TauCeti.contDiffAt_radialClamp`).

## Main definitions

* `TauCeti.radialClamp`: the radial clamp about a point.

## Main results

* `TauCeti.contDiffAt_radialClamp`: the radial clamp is smooth away from its center.
* `TauCeti.radialClamp_self`, `TauCeti.radialClamp_of_one_le`: it fixes its center, and beyond the
  threshold it is the identity.
* `TauCeti.norm_radialClamp_sub`: its distance from the center is the smooth lower truncation of
  the distance of the point; where that is positive, the clamp avoids the center
  (`TauCeti.radialClamp_ne_of_pos`).
* `TauCeti.norm_radialClamp_sub_mem_Ioc`: for `0 < a` and `b ≤ a` it moves every point other than
  the center into the punctured closed ball of radius `a`.
  It maps every point, the center included, into the closed ball of radius `a`
  (`TauCeti.norm_radialClamp_sub_le`).
* `TauCeti.le_norm_radialClamp_sub`, `TauCeti.lt_norm_radialClamp_sub`: for `a ≤ b` it moves every
  point other than the center to distance at least `a`, and for `b < a` it keeps the points beyond
  distance `b` beyond that distance.
* `TauCeti.continuous_radialClamp`: for `0 < b < a` it is continuous, its center included, since
  it is the identity near the center (`TauCeti.radialClamp_eventuallyEq_id`).
-/

public section

open Set Real

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c x : E} {a b : ℝ}

/-- The radial clamp `x ↦ c + (g(‖x - c‖) / ‖x - c‖) • (x - c)` about `c`, for the radius
`g = TauCeti.smoothLowerTruncation a b`: it moves each point `x ≠ c` along its ray from `c` to the
distance `g(‖x - c‖)`, and fixes `c`. -/
noncomputable def radialClamp (c : E) (a b : ℝ) (x : E) : E :=
  c + radialRescale (fun r ↦ smoothLowerTruncation a b r / r) (x - c)

theorem radialClamp_def (c : E) (a b : ℝ) (x : E) :
    radialClamp c a b x = c + radialRescale (fun r ↦ smoothLowerTruncation a b r / r) (x - c) :=
  (rfl)

/-- The radial clamp fixes its center. -/
@[simp]
theorem radialClamp_self (c : E) (a b : ℝ) : radialClamp c a b c = c := by
  simp [radialClamp]

/-- Beyond the threshold `b`, on the side away from `a`, the radial clamp is the identity. -/
theorem radialClamp_of_one_le (h : 1 ≤ (‖x - c‖ - a) / (b - a)) : radialClamp c a b x = x := by
  rcases eq_or_ne x c with rfl | hx
  · simp [radialClamp]
  · rw [radialClamp, radialRescale_of_eq_one, add_sub_cancel]
    rw [smoothLowerTruncation_of_one_le_div h, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]

/-- The distance of the radial clamp from the center is the absolute value of the smooth lower
truncation of the distance of the point. -/
theorem norm_radialClamp_sub (hx : x ≠ c) :
    ‖radialClamp c a b x - c‖ = |smoothLowerTruncation a b ‖x - c‖| := by
  rw [radialClamp, add_sub_cancel_left, norm_radialRescale, abs_div, abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]

/-- Where the smooth lower truncation of the distance of the point is positive, it is the distance
of the radial clamp from the center. -/
theorem norm_radialClamp_sub_of_pos (hx : x ≠ c) (h : 0 < smoothLowerTruncation a b ‖x - c‖) :
    ‖radialClamp c a b x - c‖ = smoothLowerTruncation a b ‖x - c‖ := by
  rw [norm_radialClamp_sub hx, abs_of_pos h]

/-- Where the smooth lower truncation of the distance of the point is positive, the radial clamp
avoids the center. -/
theorem radialClamp_ne_of_pos (hx : x ≠ c) (h : 0 < smoothLowerTruncation a b ‖x - c‖) :
    radialClamp c a b x ≠ c := fun he ↦ by
  have hn := norm_radialClamp_sub_of_pos hx h
  rw [he, sub_self, norm_zero] at hn
  exact h.ne hn

/-- When the threshold `b` lies below `a > 0`, the radial clamp moves every point `x ≠ c` into the
punctured closed ball of radius `a` about `c`. -/
theorem norm_radialClamp_sub_mem_Ioc (ha : 0 < a) (hba : b ≤ a) (hx : x ≠ c) :
    ‖radialClamp c a b x - c‖ ∈ Ioc 0 a := by
  have hd : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  -- The clamped distance lies between `‖x - c‖` and `a`, and is `a` beyond `a`.
  have hg : smoothLowerTruncation a b ‖x - c‖ ∈ Ioc 0 a := by
    rcases le_or_gt ‖x - c‖ a with h | h
    · have hm := uIcc_of_ge h ▸ smoothLowerTruncation_mem_uIcc a b ‖x - c‖
      exact ⟨hd.trans_le hm.1, hm.2⟩
    · rw [smoothLowerTruncation_of_div_nonpos
        (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))]
      exact ⟨ha, le_rfl⟩
  rw [norm_radialClamp_sub_of_pos hx hg.1]
  exact hg

/-- For `0 < a` and `b ≤ a` the radial clamp pulls everything into the closed ball of radius `a`
about its center. -/
theorem norm_radialClamp_sub_le (ha : 0 < a) (hba : b ≤ a) (x : E) :
    ‖radialClamp c a b x - c‖ ≤ a := by
  rcases eq_or_ne x c with rfl | hx
  · simp [radialClamp, ha.le]
  · exact (norm_radialClamp_sub_mem_Ioc ha hba hx).2

/-- When the threshold `b` is at least `a`, the radial clamp moves every point `x ≠ c` to distance
at least `a` from `c`. -/
theorem le_norm_radialClamp_sub (hab : a ≤ b) (hx : x ≠ c) : a ≤ ‖radialClamp c a b x - c‖ := by
  rw [norm_radialClamp_sub hx]
  refine le_trans ?_ (le_abs_self _)
  rcases le_or_gt ‖x - c‖ a with h | h
  · rw [smoothLowerTruncation_of_div_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  · rcases mem_uIcc.1 (smoothLowerTruncation_mem_uIcc a b ‖x - c‖) with hm | hm <;>
      linarith [hm.1]

/-- When the threshold `b` lies below `a`, the radial clamp keeps every point at distance more than
`b` from `c` at distance more than `b`. -/
theorem lt_norm_radialClamp_sub (hba : b < a) (hx : b < ‖x - c‖) :
    b < ‖radialClamp c a b x - c‖ := by
  rcases eq_or_ne x c with rfl | hxc
  · simpa [radialClamp] using hx
  · have hv : b < smoothLowerTruncation a b ‖x - c‖ := by
      rcases mem_uIcc.1 (smoothLowerTruncation_mem_uIcc a b ‖x - c‖) with hm | hm <;>
        linarith [hm.1]
    rw [norm_radialClamp_sub hxc]
    exact hv.trans_le (le_abs_self _)

/-- For `0 < b < a` the radial clamp is the identity near its center. -/
theorem radialClamp_eventuallyEq_id (hb : 0 < b) (hba : b < a) :
    radialClamp c a b =ᶠ[nhds c] id := by
  filter_upwards [Metric.ball_mem_nhds c hb] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))

/-- **A radial clamp onto a sphere from outside is continuous.** For `0 < b < a` the clamp, which
pulls everything outside the sphere of radius `a` onto it and is the identity inside the ball of
radius `b`, is continuous everywhere, its center included. -/
theorem continuous_radialClamp (c : E) (hb : 0 < b) (hba : b < a) :
    Continuous (radialClamp c a b) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x c with rfl | hx
  · exact continuousAt_id.congr (radialClamp_eventuallyEq_id hb hba).symm
  · have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
    have hs : ContinuousAt (fun y ↦ y - c) x := continuousAt_id.sub continuousAt_const
    have hg : ContinuousAt (fun r ↦ smoothLowerTruncation a b r / r) ‖x - c‖ :=
      ((contDiff_smoothLowerTruncation a b (n := 0)).continuous.continuousAt).div
        continuousAt_id hn
    simp only [funext (radialClamp_def c a b), radialRescale_apply]
    exact continuousAt_const.add ((hg.comp (f := fun y ↦ ‖y - c‖) hs.norm).smul hs)

end NormedSpace

/-- **The radial clamp is smooth away from its center.** -/
theorem contDiffAt_radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    (a b : ℝ) {n : ℕ∞} {x : E} (hx : x ≠ c) : ContDiffAt ℝ n (radialClamp c a b) x := by
  have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  exact contDiffAt_const.add ((contDiffAt_radialRescale (sub_ne_zero.2 hx)
    (((contDiff_smoothLowerTruncation a b).contDiffAt).div contDiffAt_id hn)).comp x
    (contDiffAt_id.sub contDiffAt_const))

end TauCeti
