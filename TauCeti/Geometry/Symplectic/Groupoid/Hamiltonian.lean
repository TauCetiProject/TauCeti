/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Action
public import TauCeti.Geometry.Symplectic.Groupoid.Cotangent
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Coadjoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ShiftingForm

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
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_add`): the action map
`(g, x) ↦ g • x` pulls `σ` back to the pullback of the left-trivialized canonical form along
`(g, x) ↦ (g, μ x)`, plus `pr_X^* σ`. This only needs a moment map whose moment cocycle vanishes,
not coadjoint equivariance. Indeed, write a tangent vector of `G × X` at `(g, x)` as the
pair of the left translate of `ξ ∈ 𝔤` and `v ∈ T_x X`. The action map sends it to
`d(g •)(ξ_X + v)`, and as `g` preserves `σ`,

`σ(d(g •)(ξ_X + v), d(g •)(η_X + w)) = σ(ξ_X, η_X) + σ(ξ_X, w) - σ(η_X, v) + σ(v, w)`.

By the moment map equation the cross terms are `⟨dμ(w), ξ⟩ - ⟨dμ(v), η⟩`, and by infinitesimal
equivariance `σ(ξ_X, η_X) = μ(x) ⁅ξ, η⁆`. In the left trivialization, the canonical form at
`(g, ν)` pairs `(ξ, α)` and `(η, β)` to `β ξ - α η + ν ⁅ξ, η⁆`
(`TauCeti.CotangentBundle.eval₂_mpullback_leftTrivialization_symplecticForm`), which is the same
expression for `ν = μ(x)`, `α = dμ(v)` and `β = dμ(w)`. On the action domain, the arrow `(g, ν)`
has source `ν = μ x`, so its covector is the image of `(g, x)` under `(g, x) ↦ (g, μ x)`, and the
identity on `G × X` pulls back to multiplicativity. The pointwise computation
(`TauCeti.SmoothTwoForm.IsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField`) is the one
behind the shifting identity on a level of `μ`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_prod_leftInvariantKirillovForm`), without
restricting `x` to a level.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_add`: the action map of `G × X`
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

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  [MulAction G X] [ContMDiffSMul I K ∞ G X]
  {σ : SmoothTwoForm K X} {μ : X → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The action map of `G × X` -/

namespace IsMomentMap

/-- **The action map of a Hamiltonian action pulls the form back to the canonical form.** Let `G`
act by symplectomorphisms of `(X, σ)` with moment map `μ` whose moment cocycle vanishes, as it does
for a coadjoint-equivariant moment map. On `G × X`, the action map `(g, x) ↦ g • x` pulls `σ` back
to the pullback of the canonical symplectic form of `T*G`, in its left trivialization `G × 𝔤*`,
along `(g, x) ↦ (g, μ x)`, plus `pr_X^* σ`. -/
theorem mpullback_smul_eq_add [CompleteSpace EX]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G K X) μ)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : X ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hc : ∀ x, σ.momentCocycle (InfinitesimalAction.fundamental I G K X) μ x = 0) :
    SmoothForm.mpullback (fun p : G × X ↦ p.1 • p.2) (contMDiff_fst.smul contMDiff_snd) σ =
      SmoothForm.mpullback
          (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ))
          (contMDiff_id.prodMap h.contMDiff_toContinuousLinearMap)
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
  -- The covector map `x ↦ μ x` has differential `dμ`.
  have hdμ (u : TangentSpace K x) (ζ : GroupLieAlgebra I G) :
      mvfderiv K (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : E →L[ℝ] ℝ)) x u ζ =
        h.differential x u ζ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, h.mfderiv_toContinuousLinearMap_apply]
    exact congrFun (LinearMap.coe_toContinuousLinearMap' (h.differential x u)) ζ
  -- The Kirillov form of the covector `μ x` evaluates as `μ x` on brackets.
  have hK (ξ η : GroupLieAlgebra I G) :
      Module.Dual.kirillovForm (L := GroupLieAlgebra I G)
        ((LinearMap.toContinuousLinearMap (μ x) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ξ η =
        μ x ⁅ξ, η⁆ :=
    (Module.Dual.kirillovForm_apply (L := GroupLieAlgebra I G) _ ξ η).trans
      (congrFun (LinearMap.coe_toContinuousLinearMap' (μ x)) _)
  obtain ⟨ξ, hξ⟩ := exists_mulInvariantVectorField_eq (I := I) (g := g) v.1
  obtain ⟨η, hη⟩ := exists_mulInvariantVectorField_eq (I := I) (g := g) w.1
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_add,
    CotangentBundle.eval₂_mpullback_prodMap_leftTrivialization_symplecticForm
      h.contMDiff_toContinuousLinearMap,
    SmoothForm.eval₂_mpullback_snd, hda v hξ, hda w hη]
  dsimp only
  rw [h.eval₂_mfderiv_smul_add_fundamentalVectorField (hG g) (hc x),
    ← hξ, ← hη, mfderiv_inv_mul_mulInvariantVectorField, mfderiv_inv_mul_mulInvariantVectorField,
    Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply, hdμ w.2 ξ,
    hdμ v.2 η, hK]
  ring

end IsMomentMap

/-! ### The action of the cotangent groupoid -/

namespace IsEquivariantMomentMap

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
        q.1.left = h.toMulActionHom.toActionCategory q.2} ↦ (q.val.1.hom.hom, q.val.2) :=
    ((ActionGroupoid.contMDiff_productLabel I 𝓘(ℝ, CoadjointModule I G) ∞ G
      (CoadjointModule I G)).comp hemb.fst).prodMk hemb.snd
  rw [isMultiplicativeAction_iff_mpullback]
  have key := congrArg (SmoothForm.mpullback _ hU)
    (h.toIsMomentMap.mpullback_smul_eq_add hG h.momentCocycle_eq_zero)
  rw [map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback] at key
  rw [CotangentGroupoid.symplecticForm_def, SmoothForm.mpullback_mpullback]
  -- On the action domain, the action map is `((g, ν), x) ↦ g • x`.
  refine (SmoothForm.mpullback_congr _ _ (funext fun _ ↦
    GroupoidAction.act_actionCategory _ _ _ _) σ).trans (key.trans ?_)
  -- The covector of the arrow `(g, ν)` is the image of `(g, μ x)`, since its source is `μ x`.
  congr 1
  refine SmoothForm.mpullback_congr _ _ (funext fun q ↦ ?_) _
  have hsrc : q.val.1.left.back = h.toMulActionHom q.val.2 :=
    (congrArg ActionCategory.back q.property).trans (MulActionHom.back_toActionCategory _ _)
  simp only [Function.comp_apply, Prod.map_apply, id_eq, CotangentGroupoid.arrowDiffeomorph_apply,
    hsrc, of_symm_toMulActionHom]
  -- Both sides are now `leftTrivialization (g, toContinuousLinearMap (μ x))`, up to the instances
  -- in the type `E →L[ℝ] ℝ` of the covector: the right side, from the ascription in
  -- `mpullback_smul_eq_add`, uses `Real.semiring`, while the left side, from the type of
  -- `LinearMap.toContinuousLinearMap` in `of_symm_toMulActionHom`, goes through
  -- `NontriviallyNormedField ℝ`. These instances agree after unfolding, which `rfl` checks.
  rfl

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
