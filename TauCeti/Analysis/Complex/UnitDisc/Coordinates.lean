/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm

/-!
# Vertical sections of the closed unit disc

* `Complex.mem_closedUnitDisc_iff` describes the disc by bounds on its real and imaginary parts.
* `Complex.sqrt_one_sub_sq_re_eq_abs_im` gives the height of the section above the real axis
  at a point of the unit circle.

The slice bounds underlie the PaperLib contributors' disc rescaling in
[DiskPolygon.lean](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Topology/SurfaceMappingClass/DiskPolygon.lean),
released under the Apache License 2.0.
-/

public section

namespace Complex

/-- A point lies in the closed unit disc exactly when its real part has square at most one
and its imaginary part lies between the lower and upper semicircles at that real coordinate. -/
theorem mem_closedUnitDisc_iff {z : ℂ} :
    z ∈ Metric.closedBall (0 : ℂ) 1 ↔
      z.re ^ 2 ≤ 1 ∧ -(√(1 - z.re ^ 2)) ≤ z.im ∧ z.im ≤ √(1 - z.re ^ 2) := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg z) zero_le_one, one_pow,
    ← sub_le_sub_iff_right (z.re ^ 2), sq_norm_sub_sq_re]
  constructor
  · intro him
    have hnonneg := (sq_nonneg z.im).trans him
    exact ⟨sub_nonneg.mp hnonneg, (Real.sq_le hnonneg).mp him⟩
  · rintro ⟨hre, hlo, hhi⟩
    exact (Real.sq_le (sub_nonneg.mpr hre)).mpr ⟨hlo, hhi⟩

/-- On the unit circle the height of the upper semicircle at the same real coordinate is the
absolute value of the imaginary part. -/
theorem sqrt_one_sub_sq_re_eq_abs_im {z : ℂ} (hz : ‖z‖ = 1) :
    √(1 - z.re ^ 2) = |z.im| := by
  simpa only [hz, one_pow, Real.sqrt_sq_eq_abs] using
    congrArg Real.sqrt (sq_norm_sub_sq_re z)

end Complex
