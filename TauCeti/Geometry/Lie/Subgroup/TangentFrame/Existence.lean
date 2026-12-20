/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Tangent frames of closed subgroups

A choice of basis and a left inverse gives a frame in the tangent dimension.
-/

public section

open Set

namespace Subgroup

variable {k : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} [TopologicalSpace G]

/-- An injective linear parametrization of a tangent space extends
to a frame. -/
theorem exists_projection_of_range_eq (hH : IsClosed (H : Set G))
    (hi : Function.Injective B) (hr : LinearMap.range B.toLinearMap = linearTangent ρ H) :
    ∃ P, IsTangentFrame ρ H B P := by
  obtain ⟨P, hp⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  exact ⟨P, hH, hr, hp⟩

/-- Every closed subgroup has a tangent frame in its own dimension. -/
theorem exists_tangentFrame (hH : IsClosed (H : Set G))
    (hk : Module.finrank ℝ (linearTangent ρ H) = k) :
    ∃ B : (Fin k → ℝ) →L[ℝ] R, ∃ P, IsTangentFrame ρ H B P := by
  let T := linearTangent ρ H
  obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  obtain ⟨j, B, P, h, _⟩ := TauCeti.exists_isTangentFrame_of_projection hH π hπ
  obtain rfl : j = k := h.finrank.symm.trans hk
  exact ⟨B, P, h⟩

end Subgroup
