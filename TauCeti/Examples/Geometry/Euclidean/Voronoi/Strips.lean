/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Euclidean.Voronoi.Tessellation

/-!
# The Voronoi cells of the integer points of a line in the plane

The points `(n, 0)`, `n ∈ ℤ`, form a closed discrete subset of the Euclidean plane, but their
convex hull lies in the line `y = 0`, so it is not the plane. The Voronoi cell of `(n, 0)`
contains the whole vertical line through it, so it is unbounded. So no cell is compact,
`TauCeti.voronoiTess` of these points is empty, and they do not form a tessellation. This shows
that the hypothesis on the convex hull in `TauCeti.isTessellation_voronoiTess` cannot be dropped,
while the other hypotheses hold.

Informally, the convex hull is exactly the line `y = 0` and the cells are the strips
`[n - 1/2, n + 1/2] × ℝ`; only the containments and the unboundedness above are proved here.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, §10.2, p. 471.
-/

public section

open Set Metric

namespace TauCeti.Examples.VoronoiStrips

/-- The point `(n, 0)` of the Euclidean plane. -/
noncomputable def axisPoint (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(n : ℝ), 0]

/-- The defining equation of `axisPoint`. -/
theorem axisPoint_def (n : ℤ) : axisPoint n = !₂[(n : ℝ), 0] := (rfl)

/-- The distance from the point `(a, b)` to the point `(n, 0)`. -/
theorem dist_axisPoint (a b : ℝ) (n : ℤ) :
    dist !₂[a, b] (axisPoint n) = √((a - n) ^ 2 + b ^ 2) := by
  simp [axisPoint_def, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The map `n ↦ (n, 0)` is an isometry from `ℤ` into the plane. -/
theorem isometry_axisPoint : Isometry axisPoint := by
  refine Isometry.of_dist_eq fun m n ↦ ?_
  rw [axisPoint_def, dist_axisPoint, ← Int.dist_cast_real, Real.dist_eq, zero_pow two_ne_zero,
    add_zero, Real.sqrt_sq_eq_abs]

/-- The points `(n, 0)` form a closed subset of the plane. -/
theorem isClosed_range_axisPoint : IsClosed (range axisPoint) :=
  isometry_axisPoint.isClosedEmbedding.isClosed_range

/-- The points `(n, 0)` form a discrete subset of the plane. -/
theorem isDiscrete_range_axisPoint : IsDiscrete (range axisPoint) :=
  isometry_axisPoint.isClosedEmbedding.isInducing.isDiscrete_range

/-- The convex hull of the points `(n, 0)` is not the whole plane: it lies in the line `y = 0`. -/
theorem convexHull_range_axisPoint_ne_univ : convexHull ℝ (range axisPoint) ≠ univ := by
  -- the line `y = 0` is the kernel of the second coordinate, a convex set
  let L := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hsub : convexHull ℝ (range axisPoint) ⊆ L :=
    convexHull_min (range_subset_iff.2 fun n ↦ by simp [L, axisPoint_def]) L.convex
  intro h
  have h01 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ L := hsub (h ▸ mem_univ _)
  simp [L] at h01

/-- The Voronoi cell of `(n, 0)` contains the whole vertical line through it. -/
theorem mem_voronoiCellSet_range_axisPoint (n : ℤ) (t : ℝ) :
    !₂[(n : ℝ), t] ∈ voronoiCellSet (range axisPoint) (axisPoint n) := by
  rw [mem_voronoiCellSet, forall_mem_range]
  intro m
  rw [dist_axisPoint, dist_axisPoint, sub_self, zero_pow two_ne_zero, zero_add]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- The Voronoi cell of `(n, 0)` is unbounded. -/
theorem not_isBounded_voronoiCellSet_range_axisPoint (n : ℤ) :
    ¬ Bornology.IsBounded (voronoiCellSet (range axisPoint) (axisPoint n)) := by
  rw [isBounded_iff_subset_closedBall (axisPoint n)]
  rintro ⟨R, hR⟩
  -- the point `(n, |R| + 1)` of the cell lies at distance `|R| + 1` from `(n, 0)`
  have h := hR (mem_voronoiCellSet_range_axisPoint n (|R| + 1))
  rw [mem_closedBall, dist_axisPoint, sub_self, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (by positivity)] at h
  linarith [le_abs_self R]

/-- No Voronoi cell of the points `(n, 0)` is compact, so `TauCeti.voronoiTess` of these points is
empty. -/
theorem voronoiTess_range_axisPoint : voronoiTess (range axisPoint) = ∅ := by
  refine eq_empty_of_forall_notMem fun K hK ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, hKn⟩ := mem_voronoiTess.1 hK
  exact not_isBounded_voronoiCellSet_range_axisPoint n (hKn ▸ K.isCompact.isBounded)

/-- The Voronoi cells of the points `(n, 0)` do not form a tessellation of the plane, although
these points form a closed discrete set. -/
theorem not_isTessellation_voronoiTess_range_axisPoint :
    ¬ IsTessellation (voronoiTess (range axisPoint)) := fun h ↦ by
  have hcover := h.biUnion_eq_univ
  rw [voronoiTess_range_axisPoint, biUnion_empty] at hcover
  exact empty_ne_univ hcover

end TauCeti.Examples.VoronoiStrips
