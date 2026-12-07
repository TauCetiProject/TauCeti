/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Affine.HausdorffDimension
public import Mathlib.Geometry.Polygon.Basic

/-!
# Hausdorff dimension of polygon boundaries

Every polygon edge has Hausdorff dimension at most one by the general affine-segment bound.
The finite polygon boundary has the same bound by the countable-union dimension theorem.
No finite-dimensionality or nondegeneracy assumption is needed.
-/

public section

open Set MeasureTheory

namespace Polygon

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}

/-- An edge of a polygon in a real seminormed affine space has Hausdorff dimension at most one. -/
theorem dimH_edgeSet_le_one (poly : Polygon P n) (i : Fin n) :
    dimH (poly.edgeSet ℝ i) ≤ 1 :=
  TauCeti.dimH_affineSegment_le_one _ _

/-- The boundary of a polygon in a real seminormed affine space has Hausdorff dimension at most
one. -/
theorem dimH_boundary_le_one (poly : Polygon P n) : dimH (poly.boundary ℝ) ≤ 1 := by
  rw [boundary, dimH_iUnion]
  exact iSup_le fun i => poly.dimH_edgeSet_le_one i

end Polygon
