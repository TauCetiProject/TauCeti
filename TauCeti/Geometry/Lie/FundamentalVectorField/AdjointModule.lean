/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Module
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear

/-!
# The infinitesimal action of the adjoint module on a representation

Let `F` be a finite-dimensional linear representation of the Lie group `G`. The infinitesimal
action `𝔤 × F → F`, `(ξ, v) ↦ ξ_F v` (`TauCeti.fundamentalLinearMap`), is a continuous bilinear map
on the adjoint module `TauCeti.Lie.AdjointModule`, and it is equivariant for the adjoint action on
`𝔤`: `(Ad_g ξ)_F (g v) = g (ξ_F v)`.

## Main definitions

* `TauCeti.Lie.AdjointModule.actionL`: the infinitesimal action as a continuous bilinear map on the
  adjoint module.

## Main results

* `TauCeti.Lie.AdjointModule.actionL_smul_smul`: equivariance.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.AdjointModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContMDiffSMul I 𝓘(ℝ, F) 1 G F]

variable (I G F) in
/-- The infinitesimal action `TauCeti.fundamentalLinearMap` of the Lie algebra of `G` on a
finite-dimensional representation `F`, as a continuous bilinear map on the adjoint module. -/
def actionL : AdjointModule I G →L[ℝ] F →L[ℝ] F :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F)
    (F' := F)).toLinearMap ∘ₗ fundamentalLinearMap I G F ∘ₗ
      (of (I := I) (G := G)).symm.toLinearMap)

@[simp]
theorem actionL_of_apply (ξ : GroupLieAlgebra I G) (v : F) :
    actionL I G F (of ξ) v = fundamentalLinearMap I G F ξ v := by
  simp [actionL]

/-- **Equivariance of the infinitesimal action** for the adjoint action on the Lie algebra. -/
theorem actionL_smul_smul [LieGroup I ∞ G] (g : G) (ξ : AdjointModule I G) (v : F) :
    actionL I G F (g • ξ) (g • v) = g • actionL I G F ξ v := by
  have : LieGroup I 1 G := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨ξ, rfl⟩ := of.surjective ξ
  rw [smul_of, actionL_of_apply, actionL_of_apply, smul_fundamentalLinearMap]

end TauCeti.Lie.AdjointModule
