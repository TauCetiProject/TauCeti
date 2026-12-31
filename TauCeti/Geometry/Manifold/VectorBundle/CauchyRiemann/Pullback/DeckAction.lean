/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.DeckAction
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Comp

/-!
# Pulled-back Cauchy–Riemann operators commute with the deck action

Let a group `Γ` act on a manifold `M`, and let `φ : M → N` be invariant, `φ (g • x) = φ x`; for
instance `Γ` is a group of deck transformations of a branched cover `φ`. Let `V` be a bundle over
`N`, and let `W` be a bundle over `M` with isomorphisms `Ψ x : W x ≃ V (φ x)` onto the pullback
`φ*V`. For a multiple cover `u = v ∘ φ` of a pseudoholomorphic curve, `W` is the generalized normal
bundle of `u` and `V` that of `v`. Then `Γ` acts on sections of `W` by `η ↦ η ∘ g⁻¹`
(`TauCeti.deckSectionRepresentation`) and on `W`-valued one-forms by `θ ↦ θ ∘ d(g⁻¹)`
(`TauCeti.deckFormRepresentation`), for the isomorphisms `Ψ x` with scalars restricted to `ℝ`.

If `g⁻¹` acts by a pseudoholomorphic map, the action of `g` on one-forms preserves the type `(0,1)`.
Suppose also that `Γ` acts by smooth maps, that `φ` is smooth and pseudoholomorphic, that `V` is a
smooth bundle of finite rank and `Ψ` a smooth isomorphism of bundles, and that `D'` is an operator
on `W` which corresponds under `Ψ` to the pullback `φ*D` of a real Cauchy–Riemann operator `D` on
`V`. Then `D'` commutes with the actions of `g`: `D' (g η) = g (D' η)` at `x` for every section `η`
differentiable at `g⁻¹ • x`
(`TauCeti.apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback`).

## Main results

* `TauCeti.isZeroOneForm_deckFormRepresentation`: the action preserves forms of type `(0,1)`.
* `TauCeti.apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback`: equivariance.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, TopologicalSpace (V y)]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [TopologicalSpace M] [ChartedSpace H M]

section Form

variable [∀ y, Module ℝ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] [ContMDiffConstSMul I 1 Γ M]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[ℂ] (φ *ᵖ V) x)

/-- If the action of `g⁻¹` is pseudoholomorphic at `x`, the deck action of `g` takes a form of type
`(0,1)` at `g⁻¹ • x` to a form of type `(0,1)` at `x`. -/
theorem isZeroOneForm_deckFormRepresentation [IsManifold I ∞ M]
    {j : SmoothAlmostComplexStructure I M} {g : Γ} {x : M}
    (hg : IsPseudoholomorphicAt j j (fun x : M ↦ g⁻¹ • x) x)
    {θ : ∀ x, TangentSpace I x →L[ℝ] W x} (hθ : j.IsZeroOneForm (θ (g⁻¹ • x))) :
    j.IsZeroOneForm (deckFormRepresentation I hφ (fun x ↦ (Ψ x).restrictScalars' ℝ) g θ x) := by
  -- The moved form is the pullback of `θ` along `g⁻¹`, followed by the complex linear fibre map.
  have h : deckFormRepresentation I hφ (fun x ↦ (Ψ x).restrictScalars' ℝ) g θ x =
      ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ).comp
        (formPullback I I (fun x : M ↦ g⁻¹ • x) θ x) := by
    ext v
    rw [deckFormRepresentation_apply, deckFiberEquiv_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars']
    -- The fibre of the pullback of `W` along `g⁻¹` at `x` is `W (g⁻¹ • x)` by definition.
    exact congrArg (deckFiberEquiv hφ Ψ g x) (formPullback_apply θ x v).symm
  rw [h]
  exact (isZeroOneForm_formPullback hg hθ).restrictScalars_comp _

end Form

variable [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [VectorBundle ℝ F W]
  [ContMDiffConstSMul I ∞ Γ M] {φ : C^∞⟮I, M; J, N⟯}
  (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) {Ψ : ∀ x, W x ≃L[ℂ] ((φ : M → N) *ᵖ V) x}
  (hΨ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] ((φ : M → N) *ᵖ V) x) x
      ((Ψ x).restrictScalars' ℝ : W x →L[ℝ] ((φ : M → N) *ᵖ V) x))

include hΨ

/-- **Cauchy–Riemann operators pulled back along an invariant map commute with the deck action.**
Let `Γ` act on `M` by smooth maps, with `g⁻¹` acting pseudoholomorphically, let `φ : M → N` be
smooth, pseudoholomorphic and invariant, let `Ψ : W ≅ φ*V` be a smooth isomorphism of bundles,
complex linear on the fibres, and let `D'` be an operator on `W` which corresponds under `Ψ` to
the pullback `φ*D` of a real Cauchy–Riemann operator `D` on `V`. Then `D' (g η) = g (D' η)` at `x`,
for the actions `g η = η ∘ g⁻¹` on sections and `g θ = θ ∘ d(g⁻¹)` on forms and every section `η`
differentiable at `g⁻¹ • x`. -/
theorem apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback
    [IsManifold I ∞ M] [∀ y, ContinuousSMul ℂ (V y)] [ContMDiffVectorBundle ∞ F V J]
    {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}
    {D : (Π y : N, V y) → Π y : N, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) (hφj : IsPseudoholomorphic j j' φ)
    {D' : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}
    (hD' : ∀ (s : Π x, W x) (x : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x →
        ∀ v : TangentSpace I x, Ψ x (D' s x v) =
          cauchyRiemannOperatorPullback F j φ D (fun y ↦ Ψ y (s y)) x v)
    {g : Γ} (hg : IsPseudoholomorphic j j fun x : M ↦ g⁻¹ • x) {s : ∀ x, W x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) (g⁻¹ • x)) :
    D' (deckSectionRepresentation hφ (fun x ↦ (Ψ x).restrictScalars' ℝ) g s) x =
      deckFormRepresentation I hφ (fun x ↦ (Ψ x).restrictScalars' ℝ) g (D' s) x := by
  have := FiniteDimensional.completeSpace ℝ F
  have hsx (y : M) : Ψ y (deckSectionRepresentation hφ (fun x ↦ (Ψ x).restrictScalars' ℝ) g s y) =
      fiberCast (R := ℂ) (E := V) (hφ g⁻¹ y) (Ψ (g⁻¹ • y) (s (g⁻¹ • y))) := by
    rw [deckSectionRepresentation_apply, deckFiberEquiv_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars', apply_deckFiberEquiv]
  ext v
  apply (Ψ x).injective
  rw [hD' _ x (mdifferentiableAt_deckSectionRepresentation hφ (by simp) g (hΨ _) (hΨ _) hs),
    deckFormRepresentation_apply, deckFiberEquiv_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars', apply_deckFiberEquiv, hD' s _ hs]
  have hΨs := ((hΨ _).mdifferentiableAt (by simp)).clm_bundle_apply hs
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] at hΨs
  let a : C^∞⟮I, M; I, M⟯ := ⟨fun x ↦ g⁻¹ • x, contMDiff_const_smul g⁻¹⟩
  refine Eq.trans ?_ (hD.cauchyRiemannOperatorPullback_fiberCast_apply (a := a) (φ' := φ) hφj hg
    (hφ g⁻¹) hΨs v)
  exact congrArg (fun t : Π y, ((φ : M → N) *ᵖ V) y ↦
    cauchyRiemannOperatorPullback F j φ D t x v) (funext hsx)

end TauCeti
