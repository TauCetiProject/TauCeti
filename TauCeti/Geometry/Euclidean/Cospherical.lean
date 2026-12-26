/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Collinear points on a sphere

A collinear set of points on a sphere is finite, since any three points of a sphere are affinely
independent. In particular a line segment meets a sphere in finitely many points.

## Main results

* `EuclideanGeometry.Cospherical.finite_of_collinear`: collinear cospherical sets are finite.
* `TauCeti.finite_segment_inter_sphere`: a segment meets a sphere in finitely many points.
-/

public section

open Metric Set

/-- A collinear set of points on a sphere is finite: it has at most two points. -/
theorem EuclideanGeometry.Cospherical.finite_of_collinear {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {s : Set P}
    (hs : EuclideanGeometry.Cospherical s) (hc : Collinear ℝ s) : s.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htf, ht⟩ := Set.Infinite.exists_subset_ncard_eq hinf 3
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := (two_lt_ncard_iff htf).1 (by lia)
  exact affineIndependent_iff_not_collinear_set.1
    (hs.affineIndependent_of_mem_of_ne (hts ha) (hts hb) (hts hc') hab hac hbc)
    (hc.subset (by simp [insert_subset_iff, hts ha, hts hb, hts hc']))

namespace TauCeti

/-- In a real inner product space a line segment meets a sphere in finitely many points. -/
theorem finite_segment_inter_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (r : ℝ) : (segment ℝ a b ∩ sphere c r).Finite := by
  refine EuclideanGeometry.Cospherical.finite_of_collinear ⟨c, r, fun _ hz ↦ hz.2⟩
    ((collinear_iff_exists_forall_eq_smul_vadd ℝ _).2 ⟨a, b - a, ?_⟩)
  rintro z ⟨hz, -⟩
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, rfl⟩ := hz
  exact ⟨t, add_comm _ _⟩

end TauCeti
