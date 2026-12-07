/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of affine segments

An affine segment in a real seminormed affine space is an interval image under a Lipschitz affine
map, so its Hausdorff dimension is at most one, including repeated endpoints. No finite-dimensional
ambient-space assumption is needed.
-/

public section

open Set MeasureTheory

namespace TauCeti

variable {V P : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- An affine segment in a real seminormed affine space has Hausdorff dimension at most one. -/
theorem dimH_affineSegment_le_one (x y : P) : dimH (affineSegment ℝ x y) ≤ 1 := by
  exact ((lipschitzWith_lineMap (𝕜 := ℝ) x y).dimH_image_le
    _).trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)

end TauCeti
