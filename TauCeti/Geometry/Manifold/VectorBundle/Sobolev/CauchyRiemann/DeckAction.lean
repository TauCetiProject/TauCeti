/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.DeckAction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Equivariant

/-!
# The isotypic splitting of a Cauchy–Riemann operator under a deck group

Let `φ : M → N` be a holomorphic map of Riemann surfaces, with `M` closed, and let a group `Γ` act
on `M` by biholomorphisms with `φ ∘ g = φ`. Let `W ≅ φ*V`, and let `D'` be the operator on `W`
which corresponds to the pullback `φ*D` of a real Cauchy–Riemann operator `D` on `V`. The deck
actions `η ↦ η ∘ g⁻¹` on sections of `W` and `θ ↦ θ ∘ d(g⁻¹)` on `W`-valued `(0,1)`-forms
(`TauCeti.deckSectionRepresentation`, `TauCeti.deckFormRepresentation`) are smooth maps of sections,
so they act on all Sobolev spaces, and the realizations `W^{k+1,p} → W^{k,p}` of `D'` commute with
them: they form a continuous intertwining map
(`TauCeti.IsRealCauchyRiemannOperator.deckIntertwiningMap`). For a finite group `Γ` and
`1 < p < ∞` the blocks of `D'` between the isotypic components are Fredholm, with indices adding up
to the index of `D'`.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.deckIntertwiningMap`: the realization of `D'` as a continuous
  intertwining map for the deck actions.

## Main results

* `TauCeti.isSmoothSectionMap_deckSectionRepresentation`,
  `TauCeti.isSmoothSectionMap_deckFormRepresentation`: the deck actions are by smooth maps of
  sections.
* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_isotypicMap_deckIntertwiningMap`,
  `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_sum_isotypicMap_deckIntertwiningMap`:
  the isotypic blocks are Fredholm, and their indices add up.
* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_restrictEigenspace_deckIntertwiningMap`,
  `index_sobolevSuccL_eq_index_restrictEigenspace_deckIntertwiningMap_add`: the same for
  the invariant and the anti-invariant block of a deck involution.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold ContIntertwiningMap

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
  {D : (Π y : N, V y) → Π y : N, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
  (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
  {D' : (Π x : M, W x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] W x}
  (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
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
    (fun g s ↦ funext fun x ↦ hD.apply_deckSectionRepresentation hinv hΨ hφ hDD' (hg g⁻¹)
      ((s.contMDiff (g⁻¹ • x)).mdifferentiableAt (by simp))) μ hp k

/-- The continuous linear map underlying `deckIntertwiningMap` is the realization of `D'`. -/
@[simp]
theorem toContinuousLinearMap_deckIntertwiningMap (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    (deckIntertwiningMap hinv hΨ A hg hD hφ hD' hDD' hDs μ hp k).toContinuousLinearMap =
      hD'.sobolevSuccL A hDs μ p k :=
  toContinuousLinearMap_sobolevIntertwiningMap A _ _ _ hD' hDs _ μ hp k

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ)

include hp

/-- **The isotypic blocks under a deck group are Fredholm.** For a finite group `Γ` of
biholomorphisms with `φ ∘ g = φ`, a real irreducible representation `σ` of `Γ` and `1 < p < ∞`, the
realization `W^{k+1,p} → W^{k,p}` of the pulled-back operator `D'` restricts to a Fredholm operator
between the `σ`-isotypic components of the Sobolev sections and of the Sobolev `(0,1)`-forms. -/
theorem isFredholm_isotypicMap_deckIntertwiningMap [Finite Γ] {U : Type*} [AddCommGroup U]
    [Module ℝ U] (σ : Representation ℝ Γ U) [σ.IsIrreducible] :
    letI X := SobolevSection.representation A
      (isSmoothSectionMap_deckSectionRepresentation hinv hΨ) volume p (k + 1)
    letI : AddCommGroup (X.toRepresentation.isotypicComponent σ) := Submodule.addCommGroup _
    ((deckIntertwiningMap hinv hΨ A hg hD hφ hD' hDD' hDs volume hp_top k).isotypicMap
      σ).IsFredholm :=
  isFredholm_isotypicMap_sobolevIntertwiningMap A _ _ _ hD' hDs _ hp hp_top k σ

/-- **The indices of the isotypic blocks under a deck group add up.** For a finite group `Γ` of
biholomorphisms with `φ ∘ g = φ`, a complete family `σ i` of real irreducible representations of
`Γ` and `1 < p < ∞`, the index of the pulled-back operator `D'` is the sum of the indices of its
restrictions to the isotypic components. -/
theorem index_sobolevSuccL_eq_sum_isotypicMap_deckIntertwiningMap [Finite Γ] {ι : Type*}
    [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    {σ : ∀ i, Representation ℝ Γ (U i)} (hσ : Representation.IsCompleteIrreducibleFamily σ) :
    (hD'.sobolevSuccL A hDs volume p k).index =
      ∑ i, ((deckIntertwiningMap hinv hΨ A hg hD hφ hD' hDD' hDs volume hp_top k).isotypicMap
        (σ i)).index :=
  index_sobolevSuccL_eq_sum_isotypicMap A _ _ _ hD' hDs _ hp hp_top k hσ

/-! ### The deck involution -/

section Involution

variable {g : Γ} (hgg : g * g = 1)

include hgg

/-- **The blocks `D_±` of a deck involution are Fredholm.** For `g * g = 1`, the realization
`W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, of the pulled-back operator `D'` restricts to Fredholm operators
between the sections and forms with `g w = w`, and between those with `g w = -w`. -/
theorem isFredholm_restrictEigenspace_deckIntertwiningMap :
    letI T := deckIntertwiningMap hinv hΨ A hg hD hφ hD' hDD' hDs volume hp_top k
    (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).IsFredholm ∧
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).IsFredholm :=
  isFredholm_restrictEigenspace_sobolevIntertwiningMap A _ _ _ hD' hDs _ hp hp_top k hgg

/-- **The index splits along a deck involution**: `ind D' = ind D'_+ + ind D'_-`, for the
restrictions of the pulled-back operator `D'` to the sections and forms with `g w = w` and to those
with `g w = -w`, where `g * g = 1`. -/
theorem index_sobolevSuccL_eq_index_restrictEigenspace_deckIntertwiningMap_add :
    letI T := deckIntertwiningMap hinv hΨ A hg hD hφ hD' hDD' hDs volume hp_top k
    (hD'.sobolevSuccL A hDs volume p k).index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index :=
  index_sobolevSuccL_eq_index_restrictEigenspace_add A _ _ _ hD' hDs _ hp hp_top k hgg

end Involution

end IsRealCauchyRiemannOperator

end TauCeti
