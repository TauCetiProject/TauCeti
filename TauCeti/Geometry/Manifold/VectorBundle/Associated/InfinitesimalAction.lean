/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth

/-!
# The infinitesimal action of the adjoint bundle on an associated bundle

Let `P → B` be a principal `G`-bundle and `F` a finite-dimensional linear representation of the Lie
group `G`. The infinitesimal action `𝔤 × F → F` is equivariant for the adjoint action on `𝔤`, so it
descends to a smooth fibrewise bilinear map `ad P × (P ×_G F) → P ×_G F`, with
`[p, ξ] · [p, v] = [p, ξ_F v]` in every frame `p`. The covariant derivatives induced on `P ×_G F` by
two connection forms `A` and `A'` differ by this action:

`∇^{A'}_v σ = ∇^A_v σ + (A' - A)(v) · σ`,

where the tensorial form `A' - A` is read as a one-form with values in `ad P`
(`TauCeti.PrincipalBundle.adjointBundleForm`).

## Main definitions

* `TauCeti.Lie.AdjointModule.actionL`: the infinitesimal action as a continuous bilinear map on the
  adjoint module.
* `TauCeti.AssociatedBundle.infinitesimalAction`: the smooth bilinear map
  `ad P × (P ×_G F) → P ×_G F`.

## Main results

* `TauCeti.Lie.AdjointModule.actionL_smul_smul`: equivariance.
* `TauCeti.AssociatedBundle.infinitesimalAction_mk`: the action in a principal frame.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_eq_add_infinitesimalAction`: the difference of
  the covariant derivatives induced by two connection forms.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, and Chapter III, §1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContMDiffSMul I 𝓘(ℝ, F) 1 G F]

namespace Lie.AdjointModule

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

end Lie.AdjointModule

end Model

namespace AssociatedBundle

open Lie

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

variable (IB IG P F) in
/-- **The infinitesimal action of the adjoint bundle on an associated bundle**, as a smooth
fibrewise bilinear map `ad P × (P ×_G F) → P ×_G F`. In a frame `p` it is
`[p, ξ] · [p, v] = [p, ξ_F v]` (`TauCeti.AssociatedBundle.infinitesimalAction_mk`). -/
def infinitesimalAction :
    Cₛ^∞⟮IB; AdjointModule IG G →L[ℝ] F →L[ℝ] F, fun b ↦ AdjointBundle IG G P b →L[ℝ]
      AssociatedBundle G P F b →L[ℝ] AssociatedBundle G P F b⟯ :=
  bilinearSection ∞ IB P (AdjointModule.actionL IG G F) AdjointModule.actionL_smul_smul

/-- The infinitesimal action in a principal frame. -/
@[simp]
theorem infinitesimalAction_mk {b : B} (p : P b) (ξ : GroupLieAlgebra IG G) (v : F) :
    infinitesimalAction IB IG P F b (mk G p (AdjointModule.of ξ)) (mk G p v) =
      mk G p (fundamentalLinearMap IG G F ξ v) := by
  rw [infinitesimalAction, bilinearSection_apply, bilinearMap_mk, AdjointModule.actionL_of_apply]

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG]

/-- **The difference of two induced covariant derivatives.** For connection forms `A` and `A'` on
`P`, the covariant derivatives induced on `P ×_G F` differ by the infinitesimal action of the
tensorial form `A' - A`, read as a one-form with values in the adjoint bundle:
`∇^{A'}_v σ = ∇^A_v σ + (A' - A)(v) · σ`. -/
theorem covariantDerivative_apply_eq_add_infinitesimalAction
    {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (hA' : PrincipalBundle.IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A' σ x v = covariantDerivative A σ x v +
      infinitesimalAction IB IG P F x (PrincipalBundle.adjointBundleForm IB (A' - A) x ![v])
        (σ x) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have hx := FiberBundle.mem_baseSet_trivializationAt G P x
  -- Read everything in the preferred frame `p` of `P` at `x`.
  have hσx := mk_symm_one_trivializationAt_snd (F := F) hx (σ x)
  have haction : infinitesimalAction IB IG P F x
      (PrincipalBundle.adjointBundleForm IB (A' - A) x ![v]) (σ x) =
        (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x (fundamentalLinearMap IG G F
          (mpullback (F := EG) IB (IB.prod IG) (PrincipalBundle.preferredSection G P x) (A' - A).val
            x ![v]) (trivializationAt F (AssociatedBundle G P F) x ⟨x, σ x⟩).2) := by
    rw [PrincipalBundle.adjointBundleForm_apply]
    conv_lhs => rw [← hσx]
    refine (infinitesimalAction_mk (IB := IB) (IG := IG) ((trivializationAt G P x).symm x 1)
      _ _).trans ?_
    rw [mk_eq_symmL (𝕜 := ℝ) hx, (trivializationAt G P x).apply_mk_symm hx, one_smul,
      PrincipalBundle.preferredSection_def, mpullback_apply_one]
    congr 4
    ext i
    fin_cases i
    rfl
  rw [covariantDerivative_apply_eq_symmL hA' hx hσ, covariantDerivative_apply_eq_symmL hA hx hσ,
    haction, ← map_add, add_assoc]
  -- The infinitesimal action is additive in the Lie algebra element.
  have hsub : mpullback (F := EG) IB (IB.prod IG) (PrincipalBundle.preferredSection G P x)
      (A' - A).val x ![v] = (mpullback (F := EG) IB (IB.prod IG)
        (PrincipalBundle.preferredSection G P x) A'.val x ![v] : EG) -
      mpullback (F := EG) IB (IB.prod IG) (PrincipalBundle.preferredSection G P x) A.val x
        ![v] := by
    rw [mpullback_apply_one, mpullback_apply_one, mpullback_apply_one, Submodule.coe_sub,
      Pi.sub_apply, _root_.sub_apply]
  have hsub' := (congrArg (fun ξ : EG ↦ fundamentalLinearMap IG G F (ξ : GroupLieAlgebra IG G))
    hsub).trans (map_sub (fundamentalLinearMap IG G F) _ _)
  rw [hsub', LinearMap.sub_apply, add_sub_cancel]

end AssociatedBundle

end TauCeti
