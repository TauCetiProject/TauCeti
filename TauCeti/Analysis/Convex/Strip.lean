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

This reduction allows Gaussian estimates for strips to control the centered inradius of
symmetric convex sets.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 3.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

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
  obtain ⟨x, hx, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist h0 hproper
  obtain ⟨v, hv, hsupport⟩ :=
    hC.exists_ne_zero_forall_closure_inner_sub_nonpos hne hx.2
  let ν := ‖v‖⁻¹ • v
  have hν : ‖ν‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hle (z : E) (hz : z ∈ C) : ⟪z, ν⟫ ≤ infDist (0 : E) Cᶜ := by
    have hzx : ⟪z, v⟫ ≤ ⟪x, v⟫ := by
      simpa only [inner_sub_left, sub_nonpos] using hsupport z (subset_closure hz)
    calc
      ⟪z, ν⟫ ≤ ⟪x, ν⟫ := by
        simp only [ν, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left hzx (by positivity)
      _ ≤ ‖x‖ := by simpa only [hν, mul_one] using real_inner_le_norm x ν
      _ = infDist (0 : E) Cᶜ := by simpa only [dist_zero_left] using hdist.symm
  refine ⟨ν, hν, fun z hz ↦ abs_le.2 ⟨?_, hle z hz⟩⟩
  have := hle (-z) (hneg z hz)
  rw [inner_neg_left] at this
  linarith
