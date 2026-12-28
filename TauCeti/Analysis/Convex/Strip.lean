/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Enclosing strips of symmetric convex sets

A nonempty proper symmetric convex set in a finite-dimensional real inner product space
is contained in a centered strip whose half-width is its distance from zero to the complement.
For a closed set this is exactly the radius of its largest centered ball. No boundedness or
nonempty-interior assumption is needed: a lower-dimensional set has a strip of width zero.
This follows from the half-space statement for an arbitrary proper convex set and any of its points
(`Convex.exists_norm_eq_one_forall_inner_sub_le_infDist_compl`), since a symmetric set lies in the
opposite half-space as well.

This reduction allows Gaussian estimates for strips to control the centered inradius of
symmetric convex sets.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

/-- A proper convex set, seen from one of its points `x`, lies in a half-space whose bounding
hyperplane is as far from `x` as the complement of the set: for some unit vector `v`,
`⟪z - x, v⟫ ≤ dist(x, Cᶜ)` for all `z ∈ C`. The set need not be open or closed. -/
theorem Convex.exists_norm_eq_one_forall_inner_sub_le_infDist_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hproper : C ≠ univ) {x : E} (hx : x ∈ C) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ z ∈ C, ⟪z - x, v⟫ ≤ infDist x Cᶜ := by
  obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  obtain ⟨v, hv, hsupport⟩ := hC.exists_ne_zero_forall_closure_inner_sub_nonpos ⟨x, hx⟩ hy.2
  have hν : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  refine ⟨‖v‖⁻¹ • v, hν, fun z hz ↦ ?_⟩
  have hzy : ⟪z - x, v⟫ ≤ ⟪y - x, v⟫ := by
    simpa only [inner_sub_left, sub_nonpos, sub_le_sub_iff_right] using
      hsupport z (subset_closure hz)
  calc
    ⟪z - x, ‖v‖⁻¹ • v⟫ ≤ ⟪y - x, ‖v‖⁻¹ • v⟫ := by
      simp only [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left hzy (by positivity)
    _ ≤ ‖y - x‖ := by simpa only [hν, mul_one] using real_inner_le_norm (y - x) (‖v‖⁻¹ • v)
    _ = infDist x Cᶜ := by rw [hdist, dist_comm, dist_eq_norm]

/-- A nonempty proper symmetric convex set admits an enclosing centered strip whose half-width
is its distance from zero to the complement. This includes sets with empty interior. -/
theorem Convex.exists_norm_eq_one_forall_abs_inner_le_infDist_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty)
    (hneg : ∀ x ∈ C, -x ∈ C) (hproper : C ≠ univ) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ x ∈ C, |⟪x, ν⟫| ≤ infDist (0 : E) Cᶜ := by
  have h0 : (0 : E) ∈ C := by
    obtain ⟨x, hx⟩ := hne
    simpa using hC.midpoint_mem hx (hneg x hx)
  obtain ⟨ν, hν, h⟩ := hC.exists_norm_eq_one_forall_inner_sub_le_infDist_compl hproper h0
  have hle (z : E) (hz : z ∈ C) : ⟪z, ν⟫ ≤ infDist (0 : E) Cᶜ := by simpa using h z hz
  refine ⟨ν, hν, fun z hz ↦ abs_le.2 ⟨?_, hle z hz⟩⟩
  have := hle (-z) (hneg z hz)
  rw [inner_neg_left] at this
  linarith
