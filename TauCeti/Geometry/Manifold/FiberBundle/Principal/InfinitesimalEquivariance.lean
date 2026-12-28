/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Flow

/-!
# Infinitesimal equivariance of forms on a principal bundle

Let `P → B` be a smooth principal `G`-bundle, with Lie algebra `𝔤` and bracket `β`. A `𝔤`-valued
`k`-form `η` on the total space is equivariant of type `Ad` when `R_g^* η = Ad(g⁻¹) ∘ η` for every
`g : G`. Connection forms (`TauCeti.PrincipalBundle.IsConnectionForm`) and tensorial forms of type
`Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) are equivariant. This file differentiates the
equivariance along the one-parameter groups of `G`.

The flow of the fundamental vector field `ζ♯` is right translation by `exp(u ζ)`, which pulls `η`
back to `Ad(exp(-u ζ)) ∘ η`. The velocity of the pulled-back forms at `u = 0` is the Lie derivative
(`TauCeti.hasDerivAt_mpullback_of_eq_id`), and that of the adjoint action is the bracket
(`TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero`), so

`L_{ζ♯} η = -[ζ, η]`.

The flow argument needs boundaryless models for the base and the group.

## Main results

* `TauCeti.PrincipalBundle.mlieDerivForm_rightFundamentalVectorField_apply`: `L_{ζ♯} η = -[ζ, η]`
  for an equivariant `𝔤`-valued form `η` of any degree.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG} {k : ℕ}

/-- **Infinitesimal equivariance.** If a `𝔤`-valued form `η` on the total space of a principal
bundle is equivariant, `R_g^* η = Ad(g⁻¹) ∘ η` for every `g : G`, then its Lie derivative along the
fundamental vector field `ζ♯` is `L_{ζ♯} η = -[ζ, η]`. -/
theorem mlieDerivForm_rightFundamentalVectorField_apply [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}
    (hη : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
      η.val (op g • x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i)) =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x v))
    (x : ManifoldTotalSpace G P) (ζ : GroupLieAlgebra IG G)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    mlieDerivForm (rightFundamentalVectorField (IB.prod IG) ζ) η.val x v =
      -β ζ (η.val x v) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  -- The flow of `ζ♯`: right translation by `exp(u ζ)`.
  set ψ : ℝ → ManifoldTotalSpace G P → ManifoldTotalSpace G P :=
    fun u y ↦ op (mulInvariantExp (u • ζ)) • y with hψ
  have hid : ∀ y, ψ 0 y = y := fun y ↦ by
    simp only [hψ, zero_smul, mulInvariantExp_zero, op_one, one_smul]
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (IB.prod IG)) (IB.prod IG) ∞
      (fun p : ℝ × ManifoldTotalSpace G P ↦ ψ p.1 p.2) :=
    contMDiff_op_smul.comp (contMDiff_snd.prodMk
      ((contMDiff_mulInvariantExp_smul (I := IG) (G := G) ζ).comp contMDiff_fst))
  -- The velocity of the pulled-back forms at `u = 0` is the Lie derivative `L_{ζ♯} η`.
  have hderiv := hasDerivAt_mpullback_of_eq_id (ψ := ψ)
    (V := rightFundamentalVectorField (IB.prod IG) ζ) (t := 0) x
    (Filter.Eventually.of_forall hid) (hsmooth.of_le (by simp) _)
    (Filter.Eventually.of_forall fun y ↦
      isMIntegralCurve_op_mulInvariantExp_smul (IB := IB) ζ y 0)
    (η.mdifferentiableAt x)
  have heval := ((ContinuousAlternatingMap.apply ℝ (TangentSpace (IB.prod IG) x) EG
    v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv)
  -- The pulled-back forms are `Ad(exp(-u ζ)) ∘ η`, with velocity `ad(-ζ) ∘ η` at `u = 0`.
  have had := Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G) (-ζ)
    (η.val x v)
  have hpull (u : ℝ) : mpullback (F := EG) (k := k) (IB.prod IG) (IB.prod IG) (ψ u) η.val x v =
      Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (G := G) (u • -ζ)) (η.val x v) := by
    -- CHECK: `ψ u` unfolds to right translation by `exp(u ζ)`, the map in `hη`.
    refine (mpullback_apply (ψ u) η.val x v).trans
      ((hη (mulInvariantExp (u • ζ)) x v).trans ?_)
    rw [smul_neg, mulInvariantExp_neg]
    exact (Lie.tangentAd_apply _ _).symm
  -- Both derivatives at `u = 0` are taken of the same function, after evaluation at `v`.
  have key := heval.unique (had.congr_of_eventuallyEq (Filter.Eventually.of_forall hpull))
  exact key.trans ((LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) _ _).trans
    ((neg_lie _ _).trans (congrArg Neg.neg (hβ _ _).symm)))

end TauCeti.PrincipalBundle
