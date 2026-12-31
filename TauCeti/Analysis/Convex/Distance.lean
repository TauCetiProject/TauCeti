/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Distance to a convex set

Distance to a convex set is a convex function. Its epigraph describes the closed parallel
sets with a variable radius, so convexity allows Prékopa–Leindler to be applied to their masses.
No closedness, completeness or existence of a nearest point is required.
-/

public section

open Metric Set

/-- The distance to a convex set is convex, including when the set is empty. -/
theorem Convex.convexOn_infDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ univ (fun x ↦ infDist x s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using convexOn_const (s := (univ : Set E)) (0 : ℝ) convex_univ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_mul_infDist_add_mul_infDist hne hne fun u hu v hv ↦ ?_
  refine (infDist_le_dist_of_mem (hs hu hv ha hb hab)).trans
    ((dist_add_add_le _ _ _ _).trans_eq ?_)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
