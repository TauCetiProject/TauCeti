/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of polygon boundaries

Each edge of a polygon in a real seminormed affine space is the image of an interval under an
affine map.
Consequently the boundary, a finite union of edges, has Hausdorff dimension at most one.
No finite-dimensionality or nondegeneracy assumption is needed.
-/

public section

open Set MeasureTheory

namespace Polygon

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}

/-- An edge of a polygon in a real seminormed affine space has Hausdorff dimension at most one. -/
theorem dimH_edgeSet_le_one (poly : Polygon P n) (i : Fin n) :
    dimH (poly.edgeSet ℝ i) ≤ 1 := by
  rw [edgeSet_eq_image_edgePath]
  exact ((lipschitzWith_lineMap (𝕜 := ℝ) (poly i) (poly (finRotate n i))).dimH_image_le
    _).trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

/-- The boundary of a polygon in a real seminormed affine space has Hausdorff dimension at most
one. -/
theorem dimH_boundary_le_one (poly : Polygon P n) : dimH (poly.boundary ℝ) ≤ 1 := by
  rw [boundary, dimH_iUnion]
  exact iSup_le fun i => poly.dimH_edgeSet_le_one i

end Polygon
