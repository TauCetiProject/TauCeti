/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Points on circles in the complex plane

A circle of positive radius in the complex plane has infinitely many points whose real part lies in
a given open interval, as soon as the interval contains the real part of a point inside the circle
(`TauCeti.infinite_sphere_re_mem_Ioo`). The unit circle meets the real axis in `1` and `-1`
(`TauCeti.sphere_inter_range_ofReal`).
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

/-- Both real unit directions belong to the complex unit circle. -/
@[simp]
theorem sphere_inter_realEnds :
    sphere 0 1 ∩ ({1, -1} : Set ℂ) = {1, -1} := by
  apply inter_eq_right.mpr
  simp [insert_subset_iff]

/-- The real axis meets the complex unit circle in the two real unit directions. -/
@[simp]
theorem sphere_inter_range_ofReal :
    sphere 0 1 ∩ range Complex.ofReal = ({1, -1} : Set ℂ) := by
  have h := Complex.isometry_ofReal.preimage_sphere 0 1
  rw [Complex.ofReal_zero] at h
  rw [← image_preimage_eq_inter_range, h, Real.sphere_eq_pair 0 zero_le_one]
  simp [pair_comm]

end TauCeti
