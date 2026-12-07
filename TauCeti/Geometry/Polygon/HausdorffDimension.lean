/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of polygon boundaries

Each edge of a polygon in a real normed space is the image of an interval under an affine map.
Consequently the boundary, a finite union of edges, has Hausdorff dimension at most one.
No finite-dimensionality or nondegeneracy assumption is needed.
-/

public section

open Set MeasureTheory

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- An edge of a polygon in a real normed space has Hausdorff dimension at most one. -/
theorem dimH_edgeSet_le_one (poly : Polygon E n) (i : Fin n) :
    dimH (poly.edgeSet ℝ i) ≤ 1 := by
  have hd : Differentiable ℝ (poly.edgePath ℝ i) := by
    have hcoe : (poly.edgePath ℝ i : ℝ → E) =
        fun t => t • (poly (finRotate n i) - poly i) + poly i := by
      funext t
      simp [edgePath, AffineMap.lineMap_apply]
    rw [hcoe]
    fun_prop
  rw [edgeSet_eq_image_edgePath]
  exact (dimH_mono (image_subset_range _ _)).trans (by simpa using hd.dimH_range_le)

/-- The boundary of a polygon in a real normed space has Hausdorff dimension at most one. -/
theorem dimH_boundary_le_one (poly : Polygon E n) : dimH (poly.boundary ℝ) ≤ 1 := by
  rw [boundary, dimH_iUnion]
  exact iSup_le fun i => poly.dimH_edgeSet_le_one i

end Polygon
