/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Points on circles in the complex plane

A circle of positive radius in the complex plane has infinitely many points whose real part lies in
a given open interval, as soon as the interval contains the real part of a point inside the circle
(`TauCeti.infinite_sphere_re_mem_Ioo`).

The distance of a point `z` to the circle of radius `r ≥ 0` around `c` is `|dist z c - r|`
(`Complex.infEDist_sphere`), and it is attained (`Complex.exists_mem_sphere_dist_eq`).
-/

public section

open Metric Set

namespace TauCeti

/-- A circle of positive radius `r` around `c` has infinitely many points with real part in the
interval from `s` to `t`, if this interval meets the interval from `c.re - r` to `c.re + r`. -/
theorem infinite_sphere_re_mem_Ioo {c : ℂ} {r s t : ℝ} (hr : 0 < r) (hst : s < t)
    (hs : s < c.re + r) (ht : c.re - r < t) :
    {a ∈ sphere c r | s < a.re ∧ a.re < t}.Infinite := by
  have hlt : max s (c.re - r) < min t (c.re + r) :=
    max_lt (lt_min hst hs) (lt_min ht (by linarith))
  -- Every number between these bounds is the real part of a point of the circle.
  refine Infinite.of_image Complex.re ((Ioo_infinite hlt).mono fun x hx ↦ ?_)
  obtain ⟨hsx, hx₁⟩ := max_lt_iff.1 hx.1
  obtain ⟨hxt, hx₂⟩ := lt_min_iff.1 hx.2
  have h : 0 ≤ r ^ 2 - (x - c.re) ^ 2 := by nlinarith
  refine ⟨⟨x, c.im + √(r ^ 2 - (x - c.re) ^ 2)⟩, ⟨?_, hsx, hxt⟩, rfl⟩
  rw [mem_sphere, Complex.dist_eq_re_im, Real.sqrt_eq_iff_eq_sq (by positivity) hr.le]
  simp only [add_sub_cancel_left, Real.sq_sqrt h]
  ring

end TauCeti

namespace Complex

/-- Every point `z` of the complex plane has a nearest point on the circle of radius `r ≥ 0` around
`c`, at distance `|dist z c - r|`. -/
theorem exists_mem_sphere_dist_eq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p ∈ sphere c r, dist z p = |dist z c - r| := by
  -- Take the point of the circle in the direction of `z - c`.
  refine ⟨circleMap c r (z - c).arg, circleMap_mem_sphere c hr _, ?_⟩
  have hz : z - circleMap c r (z - c).arg = ((‖z - c‖ - r : ℝ) : ℂ) * exp ((z - c).arg * I) := by
    rw [ofReal_sub, sub_mul, norm_mul_exp_arg_mul_I, circleMap]
    ring
  rw [dist_eq_norm, hz, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
    dist_eq_norm]

/-- The distance of `z` to the circle of radius `r ≥ 0` around `c` is `|dist z c - r|`. -/
theorem infEDist_sphere (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    infEDist z (sphere c r) = ENNReal.ofReal |dist z c - r| := by
  refine le_antisymm ?_ (le_infEDist.mpr fun a ha ↦ ?_)
  · obtain ⟨p, hp, hzp⟩ := exists_mem_sphere_dist_eq z c hr
    exact (infEDist_le_edist_of_mem hp).trans_eq (by rw [edist_dist, hzp])
  · rw [edist_dist, ← mem_sphere.mp ha]
    exact ENNReal.ofReal_le_ofReal (abs_dist_sub_le z a c)

end Complex
