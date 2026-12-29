/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Real.Sqrt

/-!
# Chord-length characterization on spheres

This file records chord lengths on spheres, among them a consequence of the parallelogram law
`parallelogram_law_with_norm` in a real inner product space:

* `TauCeti.norm_sub_eq_two_mul_iff_of_mem_sphere`: two points on `Metric.sphere c R` lie at the
  diameter distance `2 R` if and only if they are antipodal across `c`, `y - c = -(x - c)`.
* `TauCeti.dist_self_neg_sphere`: antipodal points of a sphere of radius `r` about zero in a real
  seminormed space are at distance `2 r`.
* `TauCeti.dist_smul_smul_of_norm_eq_one` and `TauCeti.dist_smul_smul_of_mem_sphere`:
  the distance between radial multiples of unit vectors in terms of the radii and chord distance.

The equilateral-triangle chord length `√3 R` is
`TauCeti.norm_sub_eq_sqrt_three_mul_of_add_add_eq_zero` in
`TauCeti.Analysis.InnerProductSpace.Triangle`.
-/

public section

namespace TauCeti

variable {F : Type*}

/-- Two points on a sphere of center `c` and radius `R` lie at distance `2 R` if and only if they
are antipodal across `c`. -/
theorem norm_sub_eq_two_mul_iff_of_mem_sphere [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y c : F} {R : ℝ} (hx : x ∈ Metric.sphere c R) (hy : y ∈ Metric.sphere c R) :
    ‖y - x‖ = 2 * R ↔ y - c = -(x - c) := by
  have hR : 0 ≤ R := hx ▸ dist_nonneg
  have hx' : ‖x - c‖ = R := by simpa [dist_eq_norm] using hx
  have hy' : ‖y - c‖ = R := by simpa [dist_eq_norm] using hy
  have hpar : ‖(y - c) + (x - c)‖ ^ 2 + ‖y - x‖ ^ 2 = 4 * R ^ 2 := by
    rw [← sub_sub_sub_cancel_right y x c, parallelogram_law_with_norm ℝ, hx', hy']
    ring
  constructor
  · intro h
    have h0 : ‖(y - c) + (x - c)‖ ^ 2 = 0 := by
      rw [h] at hpar
      nlinarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
  · intro h
    have hadd : (y - c) + (x - c) = 0 := add_eq_zero_iff_eq_neg.2 h
    rw [hadd, norm_zero] at hpar
    have hsq : ‖y - x‖ ^ 2 = (2 * R) ^ 2 := by nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Antipodal points of a sphere of radius `r` about zero are at distance `2 r`. -/
theorem dist_self_neg_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (x : Metric.sphere (0 : E) r) : dist x (-x) = 2 * r := by
  simp [Subtype.dist_eq, dist_eq_norm, ← two_smul ℝ, norm_smul]

/-- The distance between radial multiples of unit vectors is given by the two
radii and the original chord distance. -/
theorem dist_smul_smul_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r s : ℝ) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (r • u) (s • v) = Real.sqrt ((r - s) ^ 2 + r * s * dist u v ^ 2) := by
  have hsquare : dist (r • u) (s • v) ^ 2 = (r - s) ^ 2 + r * s * dist u v ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hu, hv, mul_one, sq_abs]
    ring
  rw [← hsquare, Real.sqrt_sq dist_nonneg]

/-- The distance between radial multiples of two points of the unit sphere. -/
theorem dist_smul_smul_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r s : ℝ) (u v : Metric.sphere (0 : E) 1) :
    dist (r • (u : E)) (s • (v : E)) = Real.sqrt ((r - s) ^ 2 + r * s * dist u v ^ 2) := by
  simpa only [Subtype.dist_eq] using
    dist_smul_smul_of_norm_eq_one r s (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)

end TauCeti
