/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth radial clamps

For radii `a ≠ b`, the **clamp radius** `TauCeti.clampRadius a b` is the smooth function
`r ↦ a + (r - a) β ((r - a) / (b - a))`, `β` the smooth transition `Real.smoothTransition`. It is
`r` once `r` lies beyond `b` on the side away from `a`, it is `a` once `r` lies on the side of `a`,
and it always lies between `a` and `r`.

The **radial clamp** `TauCeti.radialClamp c a b` about a point `c` of a real normed space moves each
point `x ≠ c` along its ray from `c` to the distance `clampRadius a b ‖x - c‖`: it is the radial
rescaling `TauCeti.radialRescale` about `c` with profile `r ↦ clampRadius a b r / r`. For
`a < b` it pushes the ball of radius `a` about `c` onto its boundary sphere and is the identity
outside the ball of radius `b`; for `b < a` it pulls everything outside the sphere of radius `a`
onto that sphere and is the identity inside the ball of radius `b`. In a real inner product space it
is smooth away from `c` (`TauCeti.contDiffAt_radialClamp`).

## Main definitions

* `TauCeti.clampRadius`: the smooth clamp of a radius between `a` and the threshold `b`.
* `TauCeti.radialClamp`: the radial clamp about a point.

## Main results

* `TauCeti.contDiffAt_radialClamp`: the radial clamp is smooth away from its center.
* `TauCeti.radialClamp_of_one_le`: beyond the threshold it is the identity.
* `TauCeti.norm_radialClamp_sub`: its distance from the center is the clamp radius.
-/

public section

open Set Real

namespace TauCeti

/-- A smooth transition from `a` to `b`, `a + (b - a) β x`, lies between `a` and `b`. -/
theorem add_sub_mul_smoothTransition_mem_uIcc (a b x : ℝ) :
    a + (b - a) * smoothTransition x ∈ uIcc a b := by
  have h₀ := smoothTransition.nonneg x
  have h₁ := smoothTransition.le_one x
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The clamp radius `a + (r - a) β ((r - a) / (b - a))`, `β` the smooth transition: it is `r`
once `r` lies beyond `b` on the side away from `a`, it is `a` once `r` lies on the side of `a`, and
it always lies between `a` and `r`. -/
noncomputable def clampRadius (a b r : ℝ) : ℝ :=
  a + (r - a) * smoothTransition ((r - a) / (b - a))

theorem clampRadius_def (a b r : ℝ) :
    clampRadius a b r = a + (r - a) * smoothTransition ((r - a) / (b - a)) :=
  (rfl)

/-- The clamp radius is smooth. -/
theorem contDiff_clampRadius (a b : ℝ) {n : ℕ∞} : ContDiff ℝ n (clampRadius a b) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The clamp radius lies between `a` and `r`. -/
theorem clampRadius_mem_uIcc (a b r : ℝ) : clampRadius a b r ∈ uIcc a r :=
  add_sub_mul_smoothTransition_mem_uIcc a r _

/-- Beyond the threshold `b`, on the side away from `a`, the clamp radius is `r`. -/
theorem clampRadius_of_one_le {a b r : ℝ} (h : 1 ≤ (r - a) / (b - a)) :
    clampRadius a b r = r := by
  rw [clampRadius, smoothTransition.one_of_one_le h]
  ring

/-- On the side of `a`, the clamp radius is `a`. -/
theorem clampRadius_of_nonpos {a b r : ℝ} (h : (r - a) / (b - a) ≤ 0) :
    clampRadius a b r = a := by
  rw [clampRadius, smoothTransition.zero_of_nonpos h]
  ring

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c x : E} {a b : ℝ}

/-- The radial clamp `x ↦ c + (g(‖x - c‖) / ‖x - c‖) • (x - c)` about `c`, for the radius
`g = TauCeti.clampRadius a b`: it moves each point `x ≠ c` along its ray from `c` to the distance
`g(‖x - c‖)`, and fixes `c`. -/
noncomputable def radialClamp (c : E) (a b : ℝ) (x : E) : E :=
  c + radialRescale (fun r ↦ clampRadius a b r / r) (x - c)

theorem radialClamp_def (c : E) (a b : ℝ) (x : E) :
    radialClamp c a b x = c + radialRescale (fun r ↦ clampRadius a b r / r) (x - c) :=
  (rfl)

/-- Beyond the threshold `b`, on the side away from `a`, the radial clamp is the identity. -/
theorem radialClamp_of_one_le (h : 1 ≤ (‖x - c‖ - a) / (b - a)) : radialClamp c a b x = x := by
  rcases eq_or_ne x c with rfl | hx
  · simp [radialClamp]
  · rw [radialClamp, radialRescale_of_eq_one, add_sub_cancel]
    rw [clampRadius_of_one_le h, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]

/-- The distance of the radial clamp from the center is the absolute value of the clamp radius. -/
theorem norm_radialClamp_sub (hx : x ≠ c) :
    ‖radialClamp c a b x - c‖ = |clampRadius a b ‖x - c‖| := by
  rw [radialClamp, add_sub_cancel_left, norm_radialRescale, abs_div, abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]

end NormedSpace

/-- **The radial clamp is smooth away from its center.** -/
theorem contDiffAt_radialClamp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    (a b : ℝ) {n : ℕ∞} {x : E} (hx : x ≠ c) : ContDiffAt ℝ n (radialClamp c a b) x := by
  have hn : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  exact contDiffAt_const.add ((contDiffAt_radialRescale (sub_ne_zero.2 hx)
    (((contDiff_clampRadius a b).contDiffAt).div contDiffAt_id hn)).comp x
    (contDiffAt_id.sub contDiffAt_const))

end TauCeti
