/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame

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
  obtain ⟨P, hp⟩ := B.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨P.toContinuousLinearMap, hH, hr, fun z ↦ LinearMap.congr_fun hp z⟩

/-- Every closed subgroup has a tangent frame in its own dimension. -/
theorem exists_tangentFrame (hH : IsClosed (H : Set G))
    (hk : Module.finrank ℝ (linearTangent ρ H) = k) :
    ∃ B : (Fin k → ℝ) →L[ℝ] R, ∃ P, IsTangentFrame ρ H B P := by
  let T := linearTangent ρ H
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin k → ℝ) T
    (by rw [Module.finrank_pi, Fintype.card_fin, hk])
  let B := T.subtype ∘ₗ e.toLinearMap
  refine ⟨B.toContinuousLinearMap, exists_projection_of_range_eq hH
    (Subtype.val_injective.comp e.injective) ?_⟩
  change LinearMap.range (T.subtype ∘ₗ e.toLinearMap) = T
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    Submodule.range_subtype]

end Subgroup
