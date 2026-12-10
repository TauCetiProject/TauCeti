/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Altitude

/-!
# Heights of a simplex

The height from a vertex of a simplex is the distance from that vertex to the affine span of the
opposite face, so it is at most the distance from the vertex to any point of that span
(`Affine.Simplex.height_le_dist_of_mem_affineSpan`), and in particular at most the length of every
edge at the vertex (`Affine.Simplex.height_le_dist`).
-/

public section

open Metric Set

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {n : ℕ} [NeZero n] (s : Simplex ℝ P n)

/-- The height from a vertex of a simplex is at most the distance from that vertex to any point
of the affine span of the opposite face. -/
theorem height_le_dist_of_mem_affineSpan {i : Fin (n + 1)} {p : P}
    (hp : p ∈ affineSpan ℝ (range (s.faceOpposite i).points)) :
    s.height i ≤ dist (s.points i) p := by
  rw [height, altitudeFoot, orthogonalProjectionSpan,
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist]
  exact infDist_le_dist_of_mem hp

/-- The height from a vertex of a simplex is at most the length of every edge at that vertex. -/
theorem height_le_dist {i j : Fin (n + 1)} (hij : i ≠ j) :
    s.height i ≤ dist (s.points i) (s.points j) :=
  s.height_le_dist_of_mem_affineSpan <| by
    rw [range_faceOpposite_points, s.mem_affineSpan_image_iff]
    exact hij.symm

end Affine.Simplex
