/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.DeckAction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Equivariant

/-!
# Pulled-back Cauchy–Riemann operators as intertwining maps for a deck group

Let `φ : M → N` be a holomorphic map of Riemann surfaces, with `M` closed, and let a group `Γ` act
on `M` by biholomorphisms with `φ ∘ g = φ`. Let `W ≅ φ*V`, and let `D'` be the operator on `W`
which corresponds to the pullback `φ*D` of a real Cauchy–Riemann operator `D` on `V`. The deck
actions `η ↦ η ∘ g⁻¹` on sections of `W` and `θ ↦ θ ∘ d(g⁻¹)` on `W`-valued `(0,1)`-forms
(`TauCeti.deckSectionRepresentation`, `TauCeti.deckFormRepresentation`) are smooth maps of sections,
so they act on all Sobolev spaces, and the realizations `W^{k+1,p} → W^{k,p}` of `D'` commute with
them: they form a continuous intertwining map
(`TauCeti.IsRealCauchyRiemannOperator.deckIntertwiningMap`). This map is an instance of
`TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap`
(`TauCeti.IsRealCauchyRiemannOperator.deckIntertwiningMap_eq_sobolevIntertwiningMap`), so for a
finite group `Γ` and `1 < p < ∞` the blocks of `D'` between the isotypic components are Fredholm
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_isotypicMap_sobolevIntertwiningMap`), with indices
adding up to the index of `D'`
(`TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_sum_isotypicMap`).

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.deckIntertwiningMap`: the realization of `D'` as a continuous
  intertwining map for the deck actions.

## Main results

* `TauCeti.isSmoothSectionMap_deckSectionRepresentation`,
  `TauCeti.isSmoothSectionMap_deckFormRepresentation`: the deck actions are by smooth maps of
  sections.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℂ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F W] [VectorBundle ℂ F W]

local instance instVectorBundleRealDeckActionV : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instVectorBundleRealDeckActionW : VectorBundle ℝ F W :=
  VectorBundle.restrictScalars ℝ ℂ F W

variable {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ Γ M]
  {φ : C^∞⟮𝓘(ℝ, ℂ), M; 𝓘(ℝ, ℂ), N⟯}
  (hinv : ∀ (g : Γ) (x : M), φ (g • x) = φ x) {Ψ : ∀ x, W x ≃L[ℂ] ((φ : M → N) *ᵖ V) x}
  (hΨ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] ((φ : M → N) *ᵖ V) x) x
      ((Ψ x).restrictScalars' ℝ : W x →L[ℝ] ((φ : M → N) *ᵖ V) x))

include hΨ

omit [T2Space M] [IsManifold 𝓘(ℂ) ∞ M] [IsManifold 𝓘(ℂ) ∞ N] in
/-- The deck action of `g` on sections is a smooth map of sections covering `x ↦ g⁻¹ • x`. -/
theorem isSmoothSectionMap_deckSectionRepresentation (g : Γ) :
    IsSmoothSectionMap ℂ F F (fun x : M ↦ g⁻¹ • x) (deckSectionRepresentation hinv Ψ g) where
  map_smul_fun f s := deckSectionRepresentation_smul hinv Ψ g f s
  contMDiff_apply s := by
    have := FiniteDimensional.completeSpace ℝ F
    exact contMDiff_deckSectionRepresentation hinv hΨ le_rfl g s.contMDiff

omit [IsManifold 𝓘(ℂ) ∞ N] in
/-- The deck action of `g` on one-forms is a smooth map of sections covering `x ↦ g⁻¹ • x`. -/
theorem isSmoothSectionMap_deckFormRepresentation [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, ℂ)] (g : Γ) :
    IsSmoothSectionMap ℂ (ℂ →L[ℝ] F) (ℂ →L[ℝ] F) (fun x : M ↦ g⁻¹ • x)
      (deckFormRepresentation 𝓘(ℝ, ℂ) hinv Ψ g) where
  map_smul_fun f θ := deckFormRepresentation_smul hinv Ψ g f θ
  contMDiff_apply θ := by
    have := FiniteDimensional.completeSpace ℝ F
    exact contMDiff_deckFormRepresentation hinv hΨ g θ.contMDiff

namespace IsRealCauchyRiemannOperator

variable [∀ y, ContinuousSMul ℂ (V y)] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F W)
  (hg : ∀ g : Γ, IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ M)
    fun x : M ↦ g • x)
  {D' : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
  (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
  {D : (Π y : N, V y) → Π y : N, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
  (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
  (hDD' : ∀ (s : Π x, W x) (x : M),
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x →
      ∀ v : TangentSpace 𝓘(ℝ, ℂ) x, Ψ x (D' s x v) =
        cauchyRiemannOperatorPullback F (ofComplexManifold ℂ M) φ D (fun y ↦ Ψ y (s y)) x v)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D' univ)

/-- **A pulled-back Cauchy–Riemann operator as an intertwining map for the deck actions.** Let `Γ`
act on the closed Riemann surface `M` by biholomorphisms with `φ ∘ g = φ`, and let `D'` be the
operator on `W ≅ φ*V` which corresponds to `φ*D`. Its realization `W^{k+1,p} → W^{k,p}`,
`1 ≤ p < ∞`, is a continuous intertwining map between the deck actions on Sobolev sections and on
Sobolev `(0,1)`-forms. -/
def deckIntertwiningMap (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) :
    ContIntertwiningMap
      (SobolevSection.representation A (isSmoothSectionMap_deckSectionRepresentation hinv hΨ)
        μ p (k + 1))
      (zeroOneSobolevSections.representation A (isSmoothSectionMap_deckFormRepresentation hinv hΨ)
        (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv Ψ (hg g⁻¹) (hθ (g⁻¹ • x)))
        μ p k) :=
  sobolevIntertwiningMap A (isSmoothSectionMap_deckSectionRepresentation hinv hΨ)
    (isSmoothSectionMap_deckFormRepresentation hinv hΨ)
    (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv Ψ (hg g⁻¹) (hθ (g⁻¹ • x))) hD' hDs
    (fun g s ↦ funext fun x ↦ apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback
      hinv hΨ hD hφ hDD' (hg g⁻¹) ((s.contMDiff (g⁻¹ • x)).mdifferentiableAt (by simp))) μ hp k

/-- `deckIntertwiningMap` is the intertwining map `sobolevIntertwiningMap` of the equivariant
operator `D'`, so the results on the blocks of the latter apply to it. -/
theorem deckIntertwiningMap_eq_sobolevIntertwiningMap (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    deckIntertwiningMap hinv hΨ A hg hD' hD hφ hDD' hDs μ hp k =
      sobolevIntertwiningMap A (isSmoothSectionMap_deckSectionRepresentation hinv hΨ)
        (isSmoothSectionMap_deckFormRepresentation hinv hΨ)
        (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv Ψ (hg g⁻¹) (hθ (g⁻¹ • x))) hD' hDs
        (fun g s ↦ funext fun x ↦
          apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback hinv hΨ hD hφ hDD'
            (hg g⁻¹) ((s.contMDiff (g⁻¹ • x)).mdifferentiableAt (by simp))) μ hp k :=
  (rfl)

/-- The continuous linear map underlying `deckIntertwiningMap` is the realization of `D'`. -/
@[simp]
theorem toContinuousLinearMap_deckIntertwiningMap (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    (deckIntertwiningMap hinv hΨ A hg hD' hD hφ hDD' hDs μ hp k).toContinuousLinearMap =
      hD'.sobolevSuccL A hDs μ p k :=
  toContinuousLinearMap_sobolevIntertwiningMap A _ _ _ hD' hDs _ μ hp k

/-- `deckIntertwiningMap` acts on Sobolev sections as the realization of `D'`. -/
@[simp]
theorem deckIntertwiningMap_apply (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : ℕ) (w : SobolevSection A μ p (k + 1)) :
    deckIntertwiningMap hinv hΨ A hg hD' hD hφ hDD' hDs μ hp k w = hD'.sobolevSuccL A hDs μ p k w :=
  sobolevIntertwiningMap_apply A _ _ _ hD' hDs _ μ hp k w

end IsRealCauchyRiemannOperator

end TauCeti
