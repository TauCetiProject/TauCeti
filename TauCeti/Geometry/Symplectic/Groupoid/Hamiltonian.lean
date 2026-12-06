/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Cotangent
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Hamiltonian actions as symplectic actions of the cotangent groupoid

Let a Lie group `G` act smoothly on a manifold `X` by symplectomorphisms of a two-form `σ`, with a
coadjoint-equivariant moment map `μ : X → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so
that `d⟨μ, ξ⟩ = ι_{ξ_X} σ` and `μ (g • x) = Ad*_g (μ x)`. Read in the continuous dual
`𝔤* = E →L[ℝ] ℝ`, `μ` is an equivariant map to the coadjoint module
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.toMulActionHom`), so the cotangent groupoid
`T*G ⇉ 𝔤*`, the action groupoid `G ⋉ 𝔤*` of the coadjoint action, acts on `X` along `μ`:

`(g, μ x) · x = g • x`

(`TauCeti.GroupoidAction.instActionCategory`), smoothly
(`TauCeti.ActionGroupoid.isLieGroupoidAction_toActionCategory`). This file proves that this action
is symplectic (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`): the
canonical form `Ω = -dλ` of `T*G` and `σ` satisfy

`act^* σ = pr_{T*G}^* Ω + pr_X^* σ`

on the action domain `{((g, ν), x) | ν = μ x}`. This is the observation of Mikami and Weinstein
that the moment map of a Hamiltonian action is the moment map of a symplectic groupoid action.

The identity is first proved on `G × X`, without any constraint
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_eq_add`): the action map
`(g, x) ↦ g • x` pulls `σ` back to the pullback of the left-trivialized canonical form along
`(g, x) ↦ (g, μ x)`, plus `pr_X^* σ`. Indeed, write a tangent vector of `G × X` at `(g, x)` as the
pair of the left translate of `ξ ∈ 𝔤` and `v ∈ T_x X`. The action map sends it to
`d(g •)(ξ_X + v)`, and as `g` preserves `σ`,

`σ(d(g •)(ξ_X + v), d(g •)(η_X + w)) = σ(ξ_X, η_X) + σ(ξ_X, w) - σ(η_X, v) + σ(v, w)`.

By the moment map equation the cross terms are `⟨dμ(w), ξ⟩ - ⟨dμ(v), η⟩`, and by infinitesimal
equivariance `σ(ξ_X, η_X) = μ(x) ⁅ξ, η⁆`. In the left trivialization, the canonical form at
`(g, ν)` pairs `(ξ, α)` and `(η, β)` to `β ξ - α η + ν ⁅ξ, η⁆`
(`TauCeti.CotangentBundle.eval₂_mpullback_leftTrivialization_symplecticForm`), which is the same
expression for `ν = μ(x)`, `α = dμ(v)` and `β = dμ(w)`. On the action domain, the arrow `(g, ν)`
has source `ν = μ x`, so its covector is the image of `(g, x)` under `(g, x) ↦ (g, μ x)`, and the
identity on `G × X` pulls back to multiplicativity. The pointwise computation is the one behind
the shifting identity on a level of `μ`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_prod_leftInvariantKirillovForm`), without
restricting `x` to a level.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.toMulActionHom`: an equivariant moment map, as an
  equivariant map to the coadjoint module `𝔤*`.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_eq_add`: the action map of `G × X`
  pulls `σ` back to the left-trivialized canonical form pulled back along `(g, x) ↦ (g, μ x)`,
  plus `pr_X^* σ`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`: the cotangent groupoid acts
  smoothly along `μ`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMultiplicativeAction`: `σ` is multiplicative
  for the action of the cotangent groupoid along `μ`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSymplecticGroupoidAction`: for a symplectic
  `σ`, the action of the cotangent groupoid along `μ` is symplectic.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
-/

public section

noncomputable section

open CategoryTheory TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  [MulAction G X] [ContMDiffSMul I K ∞ G X]
  {σ : SmoothTwoForm K X} {μ : X → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The moment map with values in the coadjoint module -/

/-- An equivariant moment map, read in the continuous dual `𝔤* = E →L[ℝ] ℝ` of the Lie algebra, as
an equivariant map to the coadjoint module. -/
def toMulActionHom [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ) :
    X →[G] CoadjointModule I G where
  toFun x := CoadjointModule.of (LinearMap.toContinuousLinearMap (μ x))
  map_smul' g x := CoadjointModule.of.symm.injective <| ContinuousLinearMap.ext fun ξ ↦ by
    rw [id_eq, CoadjointModule.of_symm_smul_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    -- Both sides are values of `LinearMap.toContinuousLinearMap`, which evaluates as `μ`.
    exact (congrArg (· ξ) (h.apply_smul g x)).trans (coadjointRepresentation_apply g (μ x) ξ)

/-- The moment map read in the continuous dual evaluates as the moment map. -/
@[simp]
theorem of_symm_toMulActionHom_apply [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ) (x : X)
    (ξ : GroupLieAlgebra I G) : CoadjointModule.of.symm (h.toMulActionHom x) ξ = μ x ξ :=
  congrArg (fun f : E →L[ℝ] ℝ ↦ f ξ) (CoadjointModule.of.symm_apply_apply _)

/-- The moment map, read in the continuous dual of the Lie algebra, is smooth. -/
theorem contMDiff_of_symm_toMulActionHom [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ) :
    ContMDiff K 𝓘(ℝ, E →L[ℝ] ℝ) ∞ fun x ↦ CoadjointModule.of.symm (h.toMulActionHom x) :=
  fun x ↦ contMDiffAt_clm_apply.2 fun ξ ↦
    ((h.contMDiff ξ).contMDiffAt (x := x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ h.of_symm_toMulActionHom_apply y ξ)

/-- An equivariant moment map is smooth as a map to the coadjoint module. -/
theorem contMDiff_toMulActionHom [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ) :
    ContMDiff K 𝓘(ℝ, CoadjointModule I G) ∞ h.toMulActionHom := by
  simpa [Function.comp_def] using
    (CoadjointModule.of : (E →L[ℝ] ℝ) ≃L[ℝ] CoadjointModule I G).toContinuousLinearMap.contMDiff
      |>.comp h.contMDiff_of_symm_toMulActionHom

/-- The derivative of the moment map, read in the continuous dual of the Lie algebra, evaluates to
the differential of the moment map. -/
theorem mfderiv_of_symm_toMulActionHom_apply [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ)
    (x : X) (v : TangentSpace K x) (ξ : E) :
    DFunLike.coe (F := E →L[ℝ] ℝ) (mfderiv K 𝓘(ℝ, E →L[ℝ] ℝ)
        (fun x ↦ CoadjointModule.of.symm (h.toMulActionHom x)) x v) ξ =
      h.toIsMomentMap.differential x v ξ := by
  have hν := (h.contMDiff_of_symm_toMulActionHom x).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply x
    (ContinuousLinearMap.apply ℝ ℝ ξ).mdifferentiableAt hν v
  have hfun : (ContinuousLinearMap.apply ℝ ℝ ξ ∘
      fun x ↦ CoadjointModule.of.symm (h.toMulActionHom x)) = fun y ↦ μ y ξ :=
    funext fun y ↦ h.of_symm_toMulActionHom_apply y ξ
  rw [ContinuousLinearMap.mfderiv_eq, hfun] at hcomp
  -- The differential of `μ` is `mvfderiv` of its components, which is `mfderiv` to `ℝ`.
  exact hcomp.symm.trans (h.toIsMomentMap.differential_apply x v ξ).symm

/-! ### The action map of `G × X` -/

/-- **A symplectomorphism on orbit and transverse directions.** Let `g` act by a symplectomorphism
and let `μ` be an equivariant moment map. Then for `ξ, η ∈ 𝔤` and `v, w ∈ T_x X`,
`σ(d(g •)(ξ_X + v), d(g •)(η_X + w)) = μ(x) ⁅ξ, η⁆ + ⟨dμ(w), ξ⟩ - ⟨dμ(v), η⟩ + σ(v, w)`.
When `v` and `w` are tangent to the level of `μ`, the cross terms vanish, which is
`TauCeti.SmoothTwoForm.IsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField`. -/
theorem eval₂_mfderiv_smul_add_fundamentalVectorField [CompleteSpace EX]
    (h : σ.IsEquivariantMomentMap μ) {g : G}
    (hg : SmoothForm.mpullback (fun x : X ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (x : X) (ξ η : GroupLieAlgebra I G) (v w : TangentSpace K x) :
    σ.eval₂ (g • x)
        (mfderiv K K (fun y : X ↦ g • y) x (fundamentalVectorField K ξ x + v))
        (mfderiv K K (fun y : X ↦ g • y) x (fundamentalVectorField K η x + w)) =
      μ x ⁅ξ, η⁆ + h.toIsMomentMap.differential x w ξ - h.toIsMomentMap.differential x v η +
        σ.eval₂ x v w := by
  -- The moment map equation `σ(ζ_X, u) = ⟨dμ(u), ζ⟩` and infinitesimal equivariance.
  have hcross (ζ : GroupLieAlgebra I G) (u : TangentSpace K x) :
      σ.eval₂ x (fundamentalVectorField K ζ x) u = h.toIsMomentMap.differential x u ζ := by
    rw [← InfinitesimalAction.fundamental_apply, ← h.toIsMomentMap.differential_apply_eq_eval₂]
  have horbit : σ.eval₂ x (fundamentalVectorField K ξ x) (fundamentalVectorField K η x) =
      μ x ⁅ξ, η⁆ := by
    simpa only [InfinitesimalAction.fundamental_apply] using
      momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero x) ξ η
  rw [← SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g),
    hg, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right, horbit, SmoothBundleForm.eval₂_swap σ x v,
    hcross, hcross]
  ring


/-- **The action map of a Hamiltonian action pulls the form back to the canonical form.** Let `G`
act by symplectomorphisms of `(X, σ)` with equivariant moment map `μ`. On `G × X`, the action map
`(g, x) ↦ g • x` pulls `σ` back to the pullback of the canonical symplectic form of `T*G`, in its
left trivialization `G × 𝔤*`, along `(g, x) ↦ (g, μ x)`, plus `pr_X^* σ`. -/
theorem mpullback_smul_eq_add [CompleteSpace EX] (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : X ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    SmoothForm.mpullback (fun p : G × X ↦ p.1 • p.2) (contMDiff_fst.smul contMDiff_snd) σ =
      SmoothForm.mpullback
          (fun p : G × X ↦ (p.1, CoadjointModule.of.symm (h.toMulActionHom p.2)))
          (contMDiff_fst.prodMk (h.contMDiff_of_symm_toMulActionHom.comp contMDiff_snd))
          (SmoothForm.mpullback (CotangentBundle.leftTrivialization I G)
            (CotangentBundle.leftTrivialization I G).contMDiff
            (CotangentBundle.symplecticForm I G)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  obtain ⟨g, x⟩ := p
  have ha : MDifferentiableAt (I.prod K) K (fun p : G × X ↦ p.1 • p.2) (g, x) :=
    (contMDiff_fst.smul contMDiff_snd :
      ContMDiff (I.prod K) K ∞ fun p : G × X ↦ p.1 • p.2).mdifferentiableAt (by simp)
  -- The action map sends `(X^L_ξ(g), u)` to `d(g •)(ξ_X + u)`.
  have hda (u : TangentSpace (I.prod K) (g, x)) {ξ : GroupLieAlgebra I G}
      (hξ : mulInvariantVectorField ξ g = u.1) :
      mfderiv (I.prod K) K (fun p : G × X ↦ p.1 • p.2) (g, x) u =
        mfderiv K K (fun y : X ↦ g • y) x
          (fundamentalVectorField K ξ x +
            (Manifold.tangentSpaceProdEquiv (I := I) (J := K) (g, x) u).2) := by
    rw [mfderiv_prod_eq_add_apply ha, map_add]
    dsimp only
    rw [← hξ, mfderiv_smul_mulInvariantVectorField, Manifold.tangentSpaceProdEquiv_apply]
  -- The map `(g, x) ↦ (g, μ x)` sends `(a, u)` to `(a, dμ u)`.
  have hν := (h.contMDiff_of_symm_toMulActionHom x).mdifferentiableAt (by simp)
  have hΨ (u : TangentSpace (I.prod K) (g, x)) :
      mfderiv (I.prod K) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun p : G × X ↦ (p.1, CoadjointModule.of.symm (h.toMulActionHom p.2))) (g, x) u =
        (u.1, mfderiv K 𝓘(ℝ, E →L[ℝ] ℝ)
          (fun x ↦ CoadjointModule.of.symm (h.toMulActionHom x)) x u.2) := by
    have hprod := mfderiv_prodMap (p := (g, x)) (f := id) (mdifferentiableAt_id (I := I)) hν
    rw [mfderiv_id] at hprod
    rw [show (fun p : G × X ↦ (p.1, CoadjointModule.of.symm (h.toMulActionHom p.2))) =
      Prod.map id (fun x ↦ CoadjointModule.of.symm (h.toMulActionHom x)) from rfl, hprod]
    rfl
  obtain ⟨ξ, hξ⟩ := exists_mulInvariantVectorField_eq (I := I) (g := g) v.1
  obtain ⟨η, hη⟩ := exists_mulInvariantVectorField_eq (I := I) (g := g) w.1
  have hdv := h.mfderiv_of_symm_toMulActionHom_apply x v.2 η
  have hdw := h.mfderiv_of_symm_toMulActionHom_apply x w.2 ξ
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback,
    SmoothForm.eval₂_mpullback_snd, hda v hξ, hda w hη, hΨ, hΨ]
  dsimp only
  -- The differentials of `(g, x) ↦ (g, μ x)` are pairs in `E × (E →L[ℝ] ℝ)`, the tangent space of
  -- the left trivialization only up to unfolding `TangentSpace`, so `rw` cannot match them.
  erw [CotangentBundle.eval₂_mpullback_leftTrivialization_symplecticForm (I := I) (G := G)]
  dsimp only
  rw [← hξ, ← hη, mfderiv_inv_mul_mulInvariantVectorField, mfderiv_inv_mul_mulInvariantVectorField,
    hdv, hdw]
  -- The Kirillov form is stated on `GroupLieAlgebra I G` and the left-trivialized covector on the
  -- model space `E`; these agree only up to unfolding `GroupLieAlgebra`, so `rw` cannot see it.
  erw [Module.Dual.kirillovForm_apply, ContinuousLinearMap.coe_coe,
    h.of_symm_toMulActionHom_apply x ⁅ξ, η⁆]
  rw [h.eval₂_mfderiv_smul_add_fundamentalVectorField (hG g)]
  rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  ring

/-! ### The action of the cotangent groupoid -/

variable [FiniteDimensional ℝ EX] [I.Boundaryless] [K.Boundaryless] [SecondCountableTopology G]

/-- **The cotangent groupoid acts smoothly along an equivariant moment map.** The arrow `(g, μ x)`
of `T*G ⇉ 𝔤*` sends `x` to `g • x`. -/
theorem isLieGroupoidAction (h : σ.IsEquivariantMomentMap μ) :
    IsLieGroupoidAction 𝓘(ℝ, CoadjointModule I G) (I.prod 𝓘(ℝ, CoadjointModule I G)) K
      h.toMulActionHom.toActionCategory :=
  ActionGroupoid.isLieGroupoidAction_toActionCategory h.contMDiff_toMulActionHom

/-- **A Hamiltonian action is multiplicative for the cotangent groupoid.** Let `G` act by
symplectomorphisms of `(X, σ)` with equivariant moment map `μ`. For the action of `T*G ⇉ 𝔤*` along
`μ`, by `(g, μ x) · x = g • x`, the form `σ` satisfies `act^* σ = pr_{T*G}^* Ω + pr_X^* σ` on the
action domain, where `Ω` is the canonical symplectic form of `T*G`. -/
theorem isMultiplicativeAction (h : σ.IsEquivariantMomentMap μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : X ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := h.isLieGroupoidAction
    σ.IsMultiplicativeAction (CotangentGroupoid.symplecticForm I G) 𝓘(ℝ, CoadjointModule I G)
      h.toMulActionHom.toActionCategory := by
  have := h.isLieGroupoidAction
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := 𝓘(ℝ, CoadjointModule I G))
    (J := I.prod 𝓘(ℝ, CoadjointModule I G)) (K := K) (p := h.toMulActionHom.toActionCategory)
  let := IsLieGroupoid.actionDomainChartedSpace 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) hμ
  have := IsLieGroupoid.isManifold_actionDomain 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) hμ
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain 𝓘(ℝ, CoadjointModule I G)
    (I.prod 𝓘(ℝ, CoadjointModule I G)) hμ).contMDiff
  -- The action domain maps to `G × X` by `U ((g, ν), x) = (g, x)`.
  have hU : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (E × CoadjointModule I G) + Module.finrank ℝ EX -
      Module.finrank ℝ (CoadjointModule I G)) → ℝ) (I.prod K) ∞
      fun q : {q : Quiver.Total (ActionCategory G (CoadjointModule I G)) × X //
        q.1.left = h.toMulActionHom.toActionCategory q.2} ↦ (q.val.1.hom.hom, q.val.2) := by
    refine ContMDiff.prodMk ?_ hemb.snd
    simpa using ((ActionGroupoid.arrowDiffeomorph I 𝓘(ℝ, CoadjointModule I G) ∞ G
      (CoadjointModule I G)).contMDiff.comp hemb.fst).fst
  rw [isMultiplicativeAction_iff_mpullback]
  have key := congrArg (SmoothForm.mpullback _ hU) (h.mpullback_smul_eq_add hG)
  rw [map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at key
  rw [CotangentGroupoid.symplecticForm_def, SmoothForm.mpullback_mpullback]
  refine (SmoothForm.mpullback_congr _ _ rfl σ).trans (key.trans ?_)
  -- The covector of the arrow `(g, ν)` is the image of `(g, μ x)`, since its source is `μ x`.
  congr 1
  refine SmoothForm.mpullback_congr _ _ (funext fun q ↦ ?_) _
  have hsrc : q.val.1.left.back = h.toMulActionHom q.val.2 :=
    (congrArg ActionCategory.back q.property).trans (MulActionHom.back_toActionCategory _ _)
  simp [CotangentGroupoid.arrowDiffeomorph_apply, hsrc]

/-- **A Hamiltonian action is a symplectic action of the cotangent groupoid** (Mikami–Weinstein).
Let `G` act by symplectomorphisms of a symplectic manifold `(X, σ)` with equivariant moment map
`μ`. Then the cotangent groupoid `T*G ⇉ 𝔤*`, with its canonical symplectic form, acts
symplectically on `(X, σ)` along `μ`, by `(g, μ x) · x = g • x`. -/
theorem isSymplecticGroupoidAction (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : X ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI := h.isLieGroupoidAction
    IsSymplecticGroupoidAction (CotangentGroupoid.symplecticForm I G) σ
      𝓘(ℝ, CoadjointModule I G) h.toMulActionHom.toActionCategory :=
  haveI := h.isLieGroupoidAction
  ⟨CotangentGroupoid.isSymplecticGroupoid_symplecticForm, hσ, h.isMultiplicativeAction hG⟩

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
