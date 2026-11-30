/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Polydiscs centred at real points

A ball in `ι → ℂ` for the sup norm is a polydisc: each coordinate of a point of `ball 0 r` has
modulus less than `r`. Taking real parts maps the polydisc `ball c r` into the ball of the same
radius around the real part of `c` in `ι → ℝ`, and complex conjugation maps it onto
`ball (star c) r`. When its centre is a real point `fun i ↦ (a i : ℂ)`, the polydisc is therefore
invariant under complex conjugation.

## Main declarations

* `Complex.pi_norm_div_lt_one_of_mem_ball`: every coordinate of a point of the polydisc
  `ball 0 r` has modulus less than `r`, so dividing it by `r` lands in the unit disc.
* `Complex.pi_re_mem_ball`: the real part of a point of a polydisc lies in the real ball around
  the real part of its centre.
* `Complex.pi_ofReal_re_mem_ball`: for a real centre, the real part, viewed as a complex point,
  lies in the polydisc.
* `Complex.pi_star_mem_ball_iff`: complex conjugation maps a polydisc onto the polydisc around
  the conjugate centre.
* `Complex.pi_star_mem_iUnion_ball_iff`: the same for a union of polydiscs.
* `Complex.pi_ofReal_mem_iUnion_ball_iff`: the real points of a union of polydiscs centred at the
  points of `U ⊆ ι → ℝ`, whose real points lie in `U`, are exactly the points of `U`.
-/

public section

open Metric Set

namespace Complex

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} {z : ι → ℂ}

/-- Every coordinate of a point of the polydisc `ball 0 r`, divided by `r`, lies in the unit
disc. -/
theorem pi_norm_div_lt_one_of_mem_ball (hz : z ∈ ball 0 r) (i : ι) : ‖z i / r‖ < 1 := by
  have hr : 0 < r := pos_of_mem_ball hz
  rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
  exact (norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.1 hz)

/-- The real part of a point of a polydisc centred at `c` lies in the ball of the same radius
around the real part of `c`. -/
theorem pi_re_mem_ball {c : ι → ℂ} (hz : z ∈ ball c r) :
    (fun i ↦ (z i).re) ∈ ball (fun i ↦ (c i).re) r := by
  have hr := pos_of_mem_ball hz
  rw [mem_ball, dist_pi_lt_iff hr] at hz ⊢
  intro i
  calc dist (z i).re (c i).re = |(z i - c i).re| := by simp [Real.dist_eq]
    _ ≤ ‖z i - c i‖ := abs_re_le_norm _
    _ < r := by simpa [dist_eq_norm] using hz i

/-- The real part of a point of a polydisc centred at a real point, viewed as a complex point,
lies in the polydisc. -/
theorem pi_ofReal_re_mem_ball (hz : z ∈ ball (fun i ↦ (a i : ℂ)) r) :
    (fun i ↦ ((z i).re : ℂ)) ∈ ball (fun i ↦ (a i : ℂ)) r := by
  have hre := pi_re_mem_ball hz
  rw [mem_ball, dist_pi_lt_iff (pos_of_mem_ball hz)] at hre ⊢
  simpa [isometry_ofReal.dist_eq] using hre

/-- Complex conjugation maps the polydisc centred at `c` onto the polydisc of the same radius
centred at the conjugate of `c`. In particular a polydisc centred at a real point is invariant
under complex conjugation. -/
theorem pi_star_mem_ball_iff {c : ι → ℂ} : star z ∈ ball c r ↔ z ∈ ball (star c) r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  simp [dist_pi_lt_iff hr, dist_conj_comm]

/-- Complex conjugation maps a union of polydiscs onto the union of the polydiscs of the same
radii centred at the conjugate centres. In particular a union of polydiscs centred at real points
is invariant under complex conjugation. -/
theorem pi_star_mem_iUnion_ball_iff {α : Sort*} {c : α → ι → ℂ} {s : α → ℝ} :
    star z ∈ ⋃ x, ball (c x) (s x) ↔ z ∈ ⋃ x, ball (star (c x)) (s x) := by
  simp only [mem_iUnion, pi_star_mem_ball_iff]

/-- The real points of a union of polydiscs of positive radii centred at the points of `U`, whose
real points lie in `U`, are exactly the points of `U`. -/
theorem pi_ofReal_mem_iUnion_ball_iff {U : Set (ι → ℝ)} {s : U → ℝ} (hs : ∀ x, 0 < s x)
    (hsU : ∀ x : U, ball (x : ι → ℝ) (s x) ⊆ U) {y : ι → ℝ} :
    (fun i ↦ (y i : ℂ)) ∈ ⋃ x : U, ball (fun i ↦ ((x : ι → ℝ) i : ℂ)) (s x) ↔ y ∈ U := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hs _)⟩⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy
  have hre := pi_re_mem_ball hx
  simp only [ofReal_re] at hre
  exact hsU x hre

end Complex
