/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Boundaryless models with corners

A model with corners on a zero-dimensional vector space has no boundary
(`ModelWithCorners.boundaryless_of_subsingleton`): its range is the whole one-point space.
Nor does one on an ultrametric normed space (`ModelWithCorners.boundaryless_of_isUltrametricDist`),
since boundary occurs only over `ℝ` and `ℂ`.
-/

public section

namespace ModelWithCorners

/-- A model with corners on a zero-dimensional vector space has no boundary. -/
instance boundaryless_of_subsingleton {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) : I.Boundaryless :=
  ⟨Set.eq_univ_of_forall fun x ↦ ⟨I.symm x, Subsingleton.elim _ _⟩⟩

/-- A model with corners on an ultrametric normed space has no boundary. -/
instance boundaryless_of_isUltrametricDist {𝕜 E H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) : I.Boundaryless := by
  by_cases h : IsRCLikeNormedField 𝕜
  · -- over `ℝ` or `ℂ`, `‖v + v‖ = 2 * ‖v‖`, so an ultrametric space is zero
    let := h.rclike 𝕜
    have : Subsingleton E := subsingleton_of_forall_eq 0 fun v ↦ by
      have h₂ : ‖v + v‖ = 2 * ‖v‖ := by rw [← two_smul 𝕜 v, norm_smul, RCLike.norm_two]
      have h₁ := IsUltrametricDist.norm_add_le_max v v
      rw [h₂, max_self] at h₁
      exact norm_le_zero_iff.1 (by linarith)
    infer_instance
  · exact ⟨I.range_eq_univ_of_not_isRCLikeNormedField h⟩

end ModelWithCorners
