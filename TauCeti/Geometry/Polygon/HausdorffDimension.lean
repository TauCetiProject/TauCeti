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
# Hausdorff dimension of affine segments and polygon boundaries

An affine segment in a real seminormed affine space is the image of an interval under a
Lipschitz affine map, so its Hausdorff dimension is at most one, including repeated endpoints.
Consequently a polygon boundary, a finite union of affine segments, has dimension at most one.
No finite-dimensionality or nondegeneracy assumption is needed.
-/

public section

open Set MeasureTheory

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- An affine segment in a real seminormed affine space has Hausdorff dimension at most one. -/
theorem dimH_affineSegment_le_one (x y : P) : dimH (affineSegment ℝ x y) ≤ 1 := by
  exact ((lipschitzWith_lineMap (𝕜 := ℝ) x y).dimH_image_le
    _).trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

namespace Polygon

variable {n : ℕ}

/-- An edge of a polygon in a real seminormed affine space has Hausdorff dimension at most one. -/
theorem dimH_edgeSet_le_one (poly : Polygon P n) (i : Fin n) :
    dimH (poly.edgeSet ℝ i) ≤ 1 :=
  dimH_affineSegment_le_one _ _

/-- The boundary of a polygon in a real seminormed affine space has Hausdorff dimension at most
one. -/
theorem dimH_boundary_le_one (poly : Polygon P n) : dimH (poly.boundary ℝ) ≤ 1 := by
  rw [boundary, dimH_iUnion]
  exact iSup_le fun i => poly.dimH_edgeSet_le_one i

end Polygon
