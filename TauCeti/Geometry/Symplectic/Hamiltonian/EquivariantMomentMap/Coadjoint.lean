/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Module
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Equivariant moment maps with values in the coadjoint module

Let a Lie group `G` act smoothly on a manifold `X` with a two-form `σ` and a coadjoint-equivariant
moment map `μ : X → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Read in the continuous
dual `𝔤* = E →L[ℝ] ℝ`, `μ` is an equivariant map to the coadjoint module
`TauCeti.Lie.CoadjointModule`, the continuous dual with the coadjoint action
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.toMulActionHom`), and it is smooth as such
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiff_toMulActionHom`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.toMulActionHom`: an equivariant moment map, as an
  equivariant map to the coadjoint module `𝔤*`.
-/

public section

noncomputable section

open TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [CompleteSpace EX]
  [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  [MulAction G X] [ContMDiffSMul I K ∞ G X]
  {σ : SmoothTwoForm K X} {μ : X → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- An equivariant moment map, read in the continuous dual `𝔤* = E →L[ℝ] ℝ` of the Lie algebra, as
an equivariant map to the coadjoint module. -/
def toMulActionHom (h : σ.IsEquivariantMomentMap μ) : X →[G] CoadjointModule I G where
  toFun x := CoadjointModule.of (LinearMap.toContinuousLinearMap (μ x))
  map_smul' g x := CoadjointModule.of.symm.injective <| ContinuousLinearMap.ext fun ξ ↦ by
    rw [id_eq, CoadjointModule.of_symm_smul_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    -- Both sides are values of `LinearMap.toContinuousLinearMap`, which evaluates as `μ`.
    exact (congrArg (· ξ) (h.apply_smul g x)).trans (coadjointRepresentation_apply g (μ x) ξ)

/-- The moment map read in the coadjoint module is the moment map read in the continuous dual. -/
@[simp]
theorem of_symm_toMulActionHom (h : σ.IsEquivariantMomentMap μ) (x : X) :
    CoadjointModule.of.symm (h.toMulActionHom x) =
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
  CoadjointModule.of.symm_apply_apply _

/-- An equivariant moment map is smooth as a map to the coadjoint module. -/
theorem contMDiff_toMulActionHom (h : σ.IsEquivariantMomentMap μ) :
    ContMDiff K 𝓘(ℝ, CoadjointModule I G) ∞ h.toMulActionHom :=
  (CoadjointModule.of : (E →L[ℝ] ℝ) ≃L[ℝ] CoadjointModule I G).toContinuousLinearMap.contMDiff
    |>.comp h.toIsMomentMap.contMDiff_toContinuousLinearMap

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
