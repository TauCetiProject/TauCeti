/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Separation
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Convex.Recession.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Enclosing strips of symmetric convex sets

A nonempty proper symmetric convex set in a finite-dimensional real inner product space
is contained in a centered strip whose half-width is its distance from zero to the complement.
For a closed set this is exactly the radius of its largest centered ball. No boundedness or
nonempty-interior assumption is needed: a lower-dimensional set has a strip of width zero.
This follows from the half-space statement for an arbitrary proper convex set and any of its points
(`Convex.exists_norm_eq_one_forall_inner_sub_le_infDist_compl`), since a symmetric set lies in the
opposite half-space as well.

If the set is closed and contains an entire affine hyperplane parallel to the sides
of its enclosing strip, it fills the strip. Closed neighborhoods of strips are again strips.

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
  obtain ⟨ν, hν, h⟩ := hC.exists_norm_eq_one_forall_inner_sub_le_infDist_compl hproper h0
  have hle (z : E) (hz : z ∈ C) : ⟪z, ν⟫ ≤ infDist (0 : E) Cᶜ := by simpa using h z hz
  refine ⟨ν, hν, fun z hz ↦ abs_le.2 ⟨?_, hle z hz⟩⟩
  have := hle (-z) (hneg z hz)
  rw [inner_neg_left] at this
  linarith

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : E} {w : ℝ}

/-- If a closed convex set inside a strip contains the normal segment joining its sides
and one entire hyperplane parallel to the sides, it is the whole strip. -/
theorem Convex.eq_setOf_abs_inner_le_of_add_orthogonal_subset {C : Set E}
    (hC : Convex ℝ C) (hc : IsClosed C) (hν : ‖ν‖ = 1)
    (hsub : C ⊆ {x | |⟪x, ν⟫| ≤ w}) (hseg : ∀ t : ℝ, |t| ≤ w → t • ν ∈ C)
    {p : E} (hfull : ∀ y ∈ (ℝ ∙ ν)ᗮ, p + y ∈ C) :
    C = {x | |⟪x, ν⟫| ≤ w} := by
  refine hsub.antisymm fun x hx ↦ ?_
  have hp : p ∈ C := by simpa using hfull 0 (Submodule.zero_mem _)
  have hy : x - ⟪x, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [inner_sub_left, real_inner_smul_left, hν]
  have hrec : x - ⟪x, ν⟫ • ν ∈ recessionCone ℝ C :=
    (hC.mem_recessionCone_iff_of_mem hc hp).2 fun t _ ↦ hfull _ (Submodule.smul_mem _ t hy)
  simpa using mem_recessionCone.1 hrec _ (hseg _ hx) 1 zero_le_one

/-- The closed neighborhood of a centered strip has the same normal, with the
neighborhood radius added to the half-width. -/
theorem TauCeti.cthickening_setOf_abs_inner_le (hν : ‖ν‖ = 1) (hw : 0 ≤ w)
    {r : ℝ} (hr : 0 ≤ r) :
    cthickening r {x | |⟪x, ν⟫| ≤ w} = {x | |⟪x, ν⟫| ≤ w + r} := by
  have hstrip (s : ℝ) : {x | |⟪x, ν⟫| ≤ s} = innerSL ℝ ν ⁻¹' closedBall 0 s := by
    ext x
    simp [mem_closedBall, Real.norm_eq_abs, real_inner_comm ν]
  rw [hstrip, hstrip]
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · have hlip : LipschitzWith 1 (innerSL ℝ ν) := by
      apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
      rw [innerSL_apply_norm, hν, NNReal.coe_one]
    simpa only [NNReal.coe_one, div_one, cthickening_closedBall hr hw, add_comm r] using
      hlip.cthickening_preimage_subset_preimage_cthickening (R := r) (closedBall 0 w)
  · have hsum := closedBall_add_closedBall hw hr (0 : ℝ) 0
    rw [add_zero] at hsum
    rw [mem_preimage, ← hsum] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    refine mem_cthickening_of_dist_le x (x - b • ν) r _ ?_ ?_
    · rw [mem_preimage, map_sub, ← hab, innerSL_apply_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one, add_sub_cancel_right]
      exact ha
    · simpa [dist_eq_norm, norm_smul, hν, mem_closedBall] using hb
