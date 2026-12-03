/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest points in finite-dimensional subspaces

Every point of a normed space over a locally compact field has a nearest point in each
finite-dimensional subspace: the distance to the subspace is attained. The subspace is proper,
and the distance from the point is a continuous function on it that tends to infinity at
infinity, so it has a minimum.

For best uniform approximation by polynomials this is the existence of a polynomial of best
approximation of given degree. The analogue over a spherically complete nonarchimedean field,
where bounded balls need not be compact, is
`Submodule.exists_infDist_eq_dist_of_sphericallyComplete`.

## Main results

* `Submodule.exists_infDist_eq_dist_of_finiteDimensional`: a finite-dimensional subspace
  contains a point at distance `Metric.infDist x F` from `x`.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011), Theorem 5.2.3.
-/

public section

open Filter Metric

/-- A finite-dimensional subspace `F` of a normed space over a locally compact field contains a
nearest point to every `x`: some `y ∈ F` has `dist x y = Metric.infDist x F`. -/
theorem Submodule.exists_infDist_eq_dist_of_finiteDimensional {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F] (x : E) :
    ∃ y ∈ F, infDist x (F : Set E) = dist x y := by
  have : ProperSpace F := FiniteDimensional.proper 𝕜 F
  -- `y ↦ dist x y` is continuous on `F` and at least `‖y‖ - ‖x‖`, so it attains a minimum.
  have htend : Tendsto (fun y : F ↦ dist x (y : E)) (cocompact F) atTop := by
    refine tendsto_atTop_mono (fun y ↦ ?_)
      (tendsto_atTop_add_const_right _ (-‖x‖) tendsto_norm_cocompact_atTop)
    rw [dist_comm, dist_eq_norm, ← sub_eq_add_neg, ← Submodule.norm_coe]
    exact norm_sub_norm_le _ _
  obtain ⟨y, hy⟩ := (by fun_prop : Continuous fun y : F ↦ dist x (y : E)).exists_forall_le htend
  exact ⟨y, y.property, le_antisymm (infDist_le_dist_of_mem y.property)
    ((le_infDist ⟨0, F.zero_mem⟩).2 fun z hz ↦ hy ⟨z, hz⟩)⟩
