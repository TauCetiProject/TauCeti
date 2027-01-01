/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.AdjointModule
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Bilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.HomExtension
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth

/-!
# The infinitesimal action of the adjoint bundle on an associated bundle

Let `P → B` be a principal `G`-bundle and `F` a finite-dimensional linear representation of the Lie
group `G`. The infinitesimal action `𝔤 × F → F` is equivariant for the adjoint action on `𝔤`
(`TauCeti.Lie.AdjointModule.actionL_smul_smul`), so it descends to a smooth fibrewise bilinear map
`ad P × (P ×_G F) → P ×_G F`, with `[p, ξ] · [p, v] = [p, ξ_F v]` in every frame `p`. Applied to the
values of a one-form, it gives the action `(T*B ⊗ ad P) × (P ×_G F) → T*B ⊗ P ×_G F`. The covariant
derivatives induced on `P ×_G F` by two connection forms `A` and `A'` differ by this action:

`∇^{A'}_v σ = ∇^A_v σ + (A' - A)(v) · σ`,

where the tensorial form `A' - A` is read as a one-form with values in `ad P`
(`TauCeti.PrincipalBundle.adjointBundleForm`).

## Main definitions

* `TauCeti.AssociatedBundle.infinitesimalAction`: the smooth bilinear map
  `ad P × (P ×_G F) → P ×_G F`.
* `TauCeti.AssociatedBundle.oneFormAction`: the smooth bilinear map
  `(T*B ⊗ ad P) × (P ×_G F) → T*B ⊗ P ×_G F`, `(a, u) ↦ a · u`.

## Main results

* `TauCeti.AssociatedBundle.infinitesimalAction_mk`: the action in a principal frame.
* `TauCeti.AssociatedBundle.infinitesimalAction_adjointModule_apply`: the infinitesimal action of
  `ad P` on itself is the bracket.
* `TauCeti.AssociatedBundle.covariantDerivative_apply_eq_add_infinitesimalAction`: the difference of
  the covariant derivatives induced by two connection forms.
* `TauCeti.AssociatedBundle.difference_covariantDerivative`: the same statement for
  `CovariantDerivative.difference`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, and Chapter III, §1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti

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

/-- The infinitesimal action of the adjoint bundle on itself is the bracket. -/
@[simp]
theorem infinitesimalAction_adjointModule_apply {x : B} (y z : AdjointBundle IG G P x) :
    infinitesimalAction IB IG P (AdjointModule IG G) x y z = ⁅y, z⁆ := by
  obtain ⟨p, X, rfl⟩ := exists_mk y
  obtain ⟨Z, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G) p).2 z
  obtain ⟨X, rfl⟩ := AdjointModule.of.surjective X
  rw [infinitesimalAction_mk, AdjointModule.fundamentalLinearMap_eq_lie, AdjointBundle.lie_mk]

variable [IsManifold IB ∞ B]

section OneForm

/-- The operator norm on bilinear maps `F × EB → F`, the instance that is found by unification.
Instance search does not reach it inside the space of trilinear maps below. -/
local instance instNormedAddCommGroupCLMCLM : NormedAddCommGroup (F →L[ℝ] EB →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `TauCeti.AssociatedBundle.instNormedAddCommGroupCLMCLM` for scalar
multiplication. -/
local instance instNormedSpaceCLMCLM : NormedSpace ℝ (F →L[ℝ] EB →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

variable [FiniteDimensional ℝ EB]

variable (IB IG P F) in
/-- **The action of `ad P`-valued one-forms on an associated bundle**, the smooth fibrewise bilinear
map `(T*B ⊗ ad P) × (P ×_G F) → T*B ⊗ P ×_G F` sending `(a, u)` to `X ↦ a(X) · u`, for the
infinitesimal action `TauCeti.AssociatedBundle.infinitesimalAction`. -/
def oneFormAction :
    Cₛ^∞⟮IB; (EB →L[ℝ] AdjointModule IG G) →L[ℝ] F →L[ℝ] EB →L[ℝ] F,
      fun x : B ↦ (TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
        AssociatedBundle G P F x →L[ℝ] TangentSpace IB x →L[ℝ] AssociatedBundle G P F x⟯ :=
  (infinitesimalAction IB IG P F).homExtension EB (fun x : B ↦ TangentSpace IB x)

@[simp]
theorem oneFormAction_apply (x : B) (a : TangentSpace IB x →L[ℝ] AdjointBundle IG G P x)
    (u : AssociatedBundle G P F x) (X : TangentSpace IB x) :
    oneFormAction IB IG P F x a u X = infinitesimalAction IB IG P F x (a X) u :=
  ContMDiffSection.homExtension_apply _ x a u X

end OneForm

variable [ContMDiffFiberBundle ∞ G P IB IG]

omit [FiniteDimensional ℝ EG] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [FiniteDimensional ℝ F] [ContinuousSMul G F] in
/-- The infinitesimal action of the pullback of a difference of forms `A' - A` along a section `p`
is the difference of the infinitesimal actions. The pullback takes values in `EG`, which is the Lie
algebra `GroupLieAlgebra IG G` by definition, and `TauCeti.fundamentalLinearMap` is linear on it. -/
private theorem fundamentalLinearMap_mpullback_sub {A A' : SmoothForm (IB.prod IG)
    (ManifoldTotalSpace G P) EG 1} (p : B → ManifoldTotalSpace G P) (x : B)
    (v : TangentSpace IB x) :
    fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG) p (A' - A).val x ![v]) =
      fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG) p A'.val x ![v]) -
        fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG) p A.val x ![v]) := by
  have hsub : mpullback (F := EG) IB (IB.prod IG) p (A' - A).val x ![v] =
      (mpullback (F := EG) IB (IB.prod IG) p A'.val x ![v] : EG) -
        mpullback (F := EG) IB (IB.prod IG) p A.val x ![v] := by
    simp
  exact (congrArg (fun ξ : EG ↦ fundamentalLinearMap IG G F (ξ : GroupLieAlgebra IG G)) hsub).trans
    (map_sub (fundamentalLinearMap IG G F) _ _)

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
      PrincipalBundle.preferredSection_def, mpullback_apply]
  rw [covariantDerivative_apply_eq_symmL hA' hx hσ, covariantDerivative_apply_eq_symmL hA hx hσ,
    haction, ← map_add]
  congr 1
  -- What remains is `X + (f A') y = X + (f A) y + (f (A' - A)) y` for the linear map `f`.
  rw [fundamentalLinearMap_mpullback_sub, LinearMap.sub_apply]
  abel

/-- The difference `∇^{A'} - ∇^A` of the covariant derivatives induced by two connection forms, as a
one-form with values in the endomorphisms of `P ×_G F`, is the infinitesimal action of `A' - A`. -/
theorem difference_covariantDerivative [ContMDiffVectorBundle 1 F (AssociatedBundle G P F) IB]
    {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (hA' : PrincipalBundle.IsConnectionForm A') (x : B)
    (w : AssociatedBundle G P F x) (v : TangentSpace IB x) :
    (covariantDerivative (F := F) A').difference (covariantDerivative A) x w v =
      infinitesimalAction IB IG P F x (PrincipalBundle.adjointBundleForm IB (A' - A) x ![v]) w := by
  rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
    covariantDerivative_apply_eq_add_infinitesimalAction hA hA'
      (FiberBundle.mdifferentiableAt_extend IB F w), FiberBundle.extend_apply_self,
    add_sub_cancel_left]

end AssociatedBundle

end TauCeti
