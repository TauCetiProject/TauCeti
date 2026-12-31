/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Separation.Connected

/-!
# Spheres of real normed spaces

A sphere of positive radius in a nontrivial real normed space determines its centre and its radius
(`Metric.sphere_eq_sphere_iff`), and in dimension at least `2` it is an infinite set
(`Metric.infinite_sphere`). So a family of spheres may be indexed by centres and radii or by the
sets of their points, for instance when circles through given points are counted.
Antipodes of a sphere of radius `r` about zero are at distance `2 r`
(`TauCeti.dist_self_neg_sphere`).
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Antipodal points of a sphere of radius `r` about zero are at distance `2 r`. -/
theorem dist_self_neg_sphere {r : ℝ} (x : Metric.sphere (0 : E) r) : dist x (-x) = 2 * r := by
  simp [Subtype.dist_eq, dist_eq_norm, ← two_smul ℝ, norm_smul]

end TauCeti

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sphere of positive radius in a nontrivial real normed space determines its centre and its
radius. -/
theorem sphere_eq_sphere_iff [Nontrivial E] {c c' : E} {r r' : ℝ} (hr : 0 < r) :
    sphere c r = sphere c' r' ↔ c = c' ∧ r = r' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hc : c = c' := by
    by_contra hne
    have hd : 0 < ‖c' - c‖ := norm_sub_pos_iff.2 (Ne.symm hne)
    -- The two points of the first sphere on the line through `c` and `c'` have distances
    -- `|r - ‖c' - c‖|` and `r + ‖c' - c‖` from `c'`.
    have hmem (s : ℝ) (hs : |s| = 1) : |s * (r / ‖c' - c‖) - 1| * ‖c' - c‖ = r' := by
      have hx : c + (s * (r / ‖c' - c‖)) • (c' - c) ∈ sphere c r := by
        simp [norm_smul, hs, abs_of_pos hr, hd.ne']
      rw [h, mem_sphere_iff_norm] at hx
      rw [← hx, ← Real.norm_eq_abs, ← norm_smul]
      congr 1
      module
    have h1 := mul_right_cancel₀ hd.ne' ((hmem 1 (by simp)).trans (hmem (-1) (by simp)).symm)
    have hpos := div_pos hr hd
    rw [abs_eq_abs] at h1
    rcases h1 with h1 | h1 <;> linarith
  subst hc
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := c).2 hr.le
  exact ⟨rfl, (mem_sphere.1 hx).symm.trans (mem_sphere.1 (h ▸ hx))⟩

/-- In a real normed space of dimension at least `2`, spheres of positive radius are infinite. -/
theorem infinite_sphere (hE : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    (sphere c r).Infinite := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := c).2 hr.le
  refine (isPreconnected_sphere hE c r).infinite_of_nontrivial ⟨x, hx, c - (x - c), ?_, fun h => ?_⟩
  · rwa [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, ← mem_sphere_iff_norm]
  · -- A point of the sphere that equals its antipode is the centre.
    have h0 : x - c = 0 := by linear_combination (norm := module) (1 / 2 : ℝ) • h
    rw [mem_sphere_iff_norm, h0, norm_zero] at hx
    exact hr.ne hx

end Metric
