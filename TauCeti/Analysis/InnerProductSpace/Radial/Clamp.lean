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
* `TauCeti.radialClamp_of_one_le`: beyond the threshold it is the identity.
* `TauCeti.norm_radialClamp_sub`: its distance from the center is the smooth lower truncation of
  the distance of the point; where that is positive, the clamp avoids the center
  (`TauCeti.radialClamp_ne_of_pos`).
* `TauCeti.norm_radialClamp_sub_le`, `TauCeti.continuous_radialClamp`: for `0 < b < a` it maps
  everything into the closed ball of radius `a`, and it is continuous, its center included, since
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

/-- For `0 ≤ b < a` the radial clamp pulls everything into the closed ball of radius `a` about
its center. -/
theorem norm_radialClamp_sub_le (hb : 0 ≤ b) (hba : b < a) (x : E) :
    ‖radialClamp c a b x - c‖ ≤ a := by
  rcases eq_or_ne x c with rfl | hx
  · simp [radialClamp, hb.trans hba.le]
  rw [norm_radialClamp_sub hx]
  rcases lt_or_ge ‖x - c‖ b with h | h
  · -- inside the ball of radius `b` the clamp is the identity
    rw [smoothLowerTruncation_of_one_le_div ((one_le_div_of_neg (by linarith)).2 (by linarith)),
      abs_norm]
    linarith
  · -- beyond it the clamp lands between the radii `b` and `a`
    have hg := uIcc_of_ge hba.le ▸ smoothLowerTruncation_mem_uIcc_of_div_le_one
      ((div_le_one_of_neg (by linarith)).2 (by linarith) : (‖x - c‖ - a) / (b - a) ≤ 1)
    rw [abs_of_nonneg (hb.trans hg.1)]
    exact hg.2

/-- For `0 < b < a` the radial clamp is the identity on the ball of radius `b` about its
center. -/
theorem radialClamp_eventuallyEq_id (hb : 0 < b) (hba : b < a) :
    radialClamp c a b =ᶠ[nhds c] id := by
  filter_upwards [Metric.ball_mem_nhds c hb] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact radialClamp_of_one_le ((one_le_div_of_neg (by linarith)).2 (by linarith))

end NormedSpace

/-- **The radial clamp is smooth away from its center.** -/
theorem contDiffAt_radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    (a b : ℝ) {n : ℕ∞} {x : E} (hx : x ≠ c) : ContDiffAt ℝ n (radialClamp c a b) x := by
  have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  exact contDiffAt_const.add ((contDiffAt_radialRescale (sub_ne_zero.2 hx)
    (((contDiff_smoothLowerTruncation a b).contDiffAt).div contDiffAt_id hn)).comp x
    (contDiffAt_id.sub contDiffAt_const))

/-- **A radial clamp onto a sphere from outside is continuous.** For `0 < b < a` the clamp, which
pulls everything outside the sphere of radius `a` onto it and is the identity inside the ball of
radius `b`, is continuous everywhere, its center included. -/
theorem continuous_radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    {a b : ℝ} (hb : 0 < b) (hba : b < a) : Continuous (radialClamp c a b) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x c with rfl | hx
  · exact continuousAt_id.congr (radialClamp_eventuallyEq_id hb hba).symm
  · exact (contDiffAt_radialClamp c a b (n := 0) hx).continuousAt

end TauCeti
