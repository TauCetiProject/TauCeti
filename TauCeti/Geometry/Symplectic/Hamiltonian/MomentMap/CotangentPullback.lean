/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LeftTrivialization
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ShiftingForm

/-!
# The action map of a Hamiltonian action pulls the form back to the canonical form

Let a Lie group `G` act smoothly on a manifold `X` by symplectomorphisms of a two-form `σ`, with a
moment map `μ : X → 𝔤*` whose moment cocycle vanishes, as it does for a coadjoint-equivariant
moment map. On `G × X`, without any constraint, the action map `(g, x) ↦ g • x` pulls `σ` back to
the pullback of the left-trivialized canonical form of `T*G` along `(g, x) ↦ (g, μ x)`, plus
`pr_X^* σ` (`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_add`).

Indeed, write a tangent vector of `G × X` at `(g, x)` as the pair of the left translate of
`ξ ∈ 𝔤` and `v ∈ T_x X`. The action map sends it to `d(g •)(ξ_X + v)`, and as `g` preserves `σ`,

`σ(d(g •)(ξ_X + v), d(g •)(η_X + w)) = σ(ξ_X, η_X) + σ(ξ_X, w) - σ(η_X, v) + σ(v, w)`.

By the moment map equation the cross terms are `⟨dμ(w), ξ⟩ - ⟨dμ(v), η⟩`, and by infinitesimal
equivariance `σ(ξ_X, η_X) = μ(x) ⁅ξ, η⁆`. In the left trivialization, the canonical form at
`(g, ν)` pairs `(ξ, α)` and `(η, β)` to `β ξ - α η + ν ⁅ξ, η⁆`
(`TauCeti.CotangentBundle.eval₂_mpullback_leftTrivialization_symplecticForm`), which is the same
expression for `ν = μ(x)`, `α = dμ(v)` and `β = dμ(w)`. The pointwise computation
(`TauCeti.SmoothTwoForm.IsMomentMap.eval₂_mfderiv_smul_add_fundamentalVectorField`) is the one
behind the shifting identity on a level of `μ`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_prod_leftInvariantKirillovForm`), without
restricting `x` to a level.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_eq_add`: the action map of `G × X`
  pulls `σ` back to the left-trivialized canonical form pulled back along `(g, x) ↦ (g, μ x)`,
  plus `pr_X^* σ`.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  [MulAction G X] [ContMDiffSMul I K ∞ G X]
  {σ : SmoothTwoForm K X} {μ : X → Module.Dual ℝ (GroupLieAlgebra I G)}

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
          (Prod.map id fun x ↦ (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E))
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
      mvfderiv K (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) x u ζ =
        h.differential x u ζ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, h.mfderiv_toContinuousLinearMap_apply]
    exact congrFun (LinearMap.coe_toContinuousLinearMap' (h.differential x u)) ζ
  -- The Kirillov form of the covector `μ x` evaluates as `μ x` on brackets.
  have hK (ξ η : GroupLieAlgebra I G) :
      Module.Dual.kirillovForm (L := GroupLieAlgebra I G)
        ((LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) : E →ₗ[ℝ] ℝ) ξ η =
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

end SmoothTwoForm

end TauCeti
