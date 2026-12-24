/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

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
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist x s) hε)
  obtain ⟨v, hv, hyv⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist y s) hε)
  calc
    infDist (a • x + b • y) s ≤ dist (a • x + b • y) (a • u + b • v) :=
      infDist_le_dist_of_mem (hs hu hv ha hb hab)
    _ ≤ a * dist x u + b * dist y v := by
      have heq : (a • x + b • y) - (a • u + b • v) =
          a • (x - u) + b • (y - v) := by module
      rw [dist_eq_norm, heq]
      simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, dist_eq_norm] using
        norm_add_le (a • (x - u)) (b • (y - v))
    _ ≤ a * (infDist x s + ε) + b * (infDist y s + ε) := by gcongr
    _ = a • infDist x s + b • infDist y s + ε := by
      simp only [smul_eq_mul]
      linear_combination ε * hab
