/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Basic

/-!
# Intersections of two circles

In a Euclidean affine plane, prescribing the distances to two distinct points leaves at most
two possibilities. We give the cardinality form of
`EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two` for counting both common points
of two circles and possible centres of circles through two points.
-/

public section

namespace Metric

open Set

/-- Two circles in a Euclidean plane with different centres or different radii have at most
two points in common. This includes spheres of radius zero or negative radius. -/
theorem encard_sphere_inter_sphere_le_two_of_finrank_eq_two {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace E] [NormedAddTorsor V E]
    (hd : Module.finrank ℝ V = 2) {c d : E} {r s : ℝ} (hne : c ≠ d ∨ r ≠ s) :
    (sphere c r ∩ sphere d s).encard ≤ 2 := by
  rcases le_or_gt (sphere c r ∩ sphere d s).encard 1 with h | h
  · exact h.trans one_le_two
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1 h
  refine (encard_le_encard ?_).trans_eq (encard_pair hxy)
  intro z hz
  simp only [mem_inter_iff, mem_sphere] at hx hy hz
  have hcd : c ≠ d := by grind
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  rw [mem_insert_iff, mem_singleton_iff]
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hcd hxy
    hx.1 hy.1 hz.1 hx.2 hy.2 hz.2

end Metric
