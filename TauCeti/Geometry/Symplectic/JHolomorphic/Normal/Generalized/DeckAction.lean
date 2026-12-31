/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.DeckAction
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Equivariant
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Pullback

/-!
# The isotypic splitting of the normal operator of a branched cover

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface and
`φ : S' → S` a holomorphic map of connected Riemann surfaces with `u ∘ φ` not constant. Let a group
`Γ` act on `S'` by biholomorphisms with `φ ∘ g = φ`, for instance the deck group of a branched cover
`φ`. The generalized normal bundle `N_(u ∘ φ)` is `φ*N_u` (`TauCeti.generalizedNormalCompEquiv`), so
`Γ` acts on its sections by `η ↦ η ∘ g⁻¹` and on `N_(u ∘ φ)`-valued one-forms by `θ ↦ θ ∘ d(g⁻¹)`.
These are the actions `TauCeti.deckSectionRepresentation` and `TauCeti.deckFormRepresentation` of a
pullback bundle, for the real linear maps underlying the isomorphisms. The normal Cauchy–Riemann
operator `D_(u ∘ φ)^N` commutes with them, as it is the pullback of `D_u^N`.

On a closed surface `S'`, for a finite group `Γ` and `1 < p < ∞`, the realization
`W^{k+1,p} → W^{k,p}` of `D_(u ∘ φ)^N` is block diagonal for the isotypic decompositions
(`ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`), each block is Fredholm, and the indices of
the blocks add up to the index of `D_(u ∘ φ)^N`. For an involution `ψ` the blocks are
`D_(u ∘ φ),±^N`, on the sections with `η ∘ ψ = ±η`.

## Main definitions

* `TauCeti.generalizedNormalDeckIntertwiningMap`: the realization of `D_(u ∘ φ)^N` on Sobolev spaces
  as a continuous intertwining map, the one of
  `TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap`
  (`TauCeti.generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap`).

## Main results

* `TauCeti.generalizedNormalCauchyRiemannOperator_deckSectionRepresentation`: `D_(u ∘ φ)^N` commutes
  with the deck actions.
* `TauCeti.isFredholm_isotypicMap_generalizedNormalDeckIntertwiningMap`,
  `TauCeti.index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_eq_sum_isotypicMap`: the
  isotypic blocks.
* `TauCeti.isFredholm_restrictEigenspace_generalizedNormalDeckIntertwiningMap`,
  `index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_eq_index_restrictEigenspace_add`:
  the blocks of an involution.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S'] [PreconnectedSpace S']
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  {φ : C^∞⟮𝓘(ℝ, ℂ), S'; 𝓘(ℝ, ℂ), S⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
  (hφ : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S) φ)
  (hneφ : ∃ x₁ x₂, u.comp φ x₁ ≠ u.comp φ x₂)
  {Γ : Type*} [Group Γ] [MulAction Γ S'] (hinv : ∀ (g : Γ) (x : S'), φ (g • x) = φ x)

/-- The composite `u ∘ φ` is pseudoholomorphic. The `id` records the statement for the bundled map
`u.comp φ`, for which the instances on the normal bundle of `u.comp φ` are found. -/
local notation "hJuφ" =>
  @id (IsPseudoholomorphic (ofComplexManifold ℂ S') J (u.comp φ)) (hJu.comp hφ)

/-- The complex structure `J_N` of the generalized normal bundle of `u`. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The complex structure `J_N` of the generalized normal bundle of `u ∘ φ`. -/
local notation "K'" => generalizedNormalComplexStructure hJuφ hneφ

/-! ### Equivariance -/

variable [ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ Γ S']
  (hg : ∀ g : Γ, IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S')
    fun x : S' ↦ g • x)
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]

/-- **The normal operator of a branched cover commutes with the deck group.** Let `Γ` act on `S'`
with `φ ∘ g = φ`, and let `g⁻¹` act pseudoholomorphically. Then
`D_(u ∘ φ)^N (g ν) = g (D_(u ∘ φ)^N ν)` at `x`, for the actions `g ν = ν ∘ g⁻¹` on sections and
`g θ = θ ∘ d(g⁻¹)` on one-forms, and every section `ν` of `N_(u ∘ φ)` differentiable at
`g⁻¹ • x`. -/
theorem generalizedNormalCauchyRiemannOperator_deckSectionRepresentation {g : Γ}
    (hg : IsPseudoholomorphic (ofComplexManifold ℂ S') (ofComplexManifold ℂ S')
      fun x : S' ↦ g⁻¹ • x) {x : S'}
    {ν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      Π y, (generalizedNormalComplexStructure hJuφ hneφ).Fiber y}
    (hν : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y))
        (g⁻¹ • x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    generalizedNormalCauchyRiemannOperator hJuφ hneφ
        (deckSectionRepresentation hinv
          (fun y ↦ (generalizedNormalCompEquiv hJu hne hφ hneφ y).restrictScalars' ℝ) g ν) x =
      deckFormRepresentation 𝓘(ℝ, ℂ) hinv
        (fun y ↦ (generalizedNormalCompEquiv hJu hne hφ hneφ y).restrictScalars' ℝ) g
        (generalizedNormalCauchyRiemannOperator hJuφ hneφ ν) x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  exact apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback hinv
    (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G)
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne G) hφ
    (fun _ _ hν v ↦ generalizedNormalCompEquiv_generalizedNormalCauchyRiemannOperator_apply hJu
      hne hφ hneφ G hν v) hg hν

/-! ### The blocks on Sobolev spaces -/

variable [T2Space S']

/-- **The normal operator of a branched cover as an intertwining map.** The realization
`W^{k+1,p} → W^{k,p}`, `1 ≤ p < ∞`, of `D_(u ∘ φ)^N` on the closed surface `S'`, as a continuous
intertwining map between the deck actions on Sobolev sections and on Sobolev `(0,1)`-forms. -/
def generalizedNormalDeckIntertwiningMap
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber)
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    ContIntertwiningMap
      (SobolevSection.representation A (isSmoothSectionMap_deckSectionRepresentation hinv
        (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G)) μ p (k + 1))
      (zeroOneSobolevSections.representation A (isSmoothSectionMap_deckFormRepresentation hinv
        (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G))
        (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv
          (generalizedNormalCompEquiv hJu hne hφ hneφ) ((hg g⁻¹).isPseudoholomorphicAt x)
          (hθ (g⁻¹ • x))) μ p k) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  IsRealCauchyRiemannOperator.sobolevIntertwiningMap A
    (isSmoothSectionMap_deckSectionRepresentation hinv
      (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G))
    (isSmoothSectionMap_deckFormRepresentation hinv
      (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G))
    (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv
      (generalizedNormalCompEquiv hJu hne hφ hneφ) ((hg g⁻¹).isPseudoholomorphicAt x)
      (hθ (g⁻¹ • x)))
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
    (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
    (fun g ν ↦ funext fun x ↦ generalizedNormalCauchyRiemannOperator_deckSectionRepresentation
      hJu hne hφ hneφ hinv G (hg g⁻¹) ((ν.contMDiff (g⁻¹ • x)).mdifferentiableAt (by simp)))
    μ hp k

/-- `TauCeti.generalizedNormalDeckIntertwiningMap` is the intertwining map
`TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap` of the equivariant operator
`D_(u ∘ φ)^N`, so the results on the blocks of the latter apply to it. -/
theorem generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber)
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A μ hp k =
      IsRealCauchyRiemannOperator.sobolevIntertwiningMap A
        (isSmoothSectionMap_deckSectionRepresentation hinv
          (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G))
        (isSmoothSectionMap_deckFormRepresentation hinv
          (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G))
        (fun g _ hθ x ↦ isZeroOneForm_deckFormRepresentation hinv
          (generalizedNormalCompEquiv hJu hne hφ hneφ) ((hg g⁻¹).isPseudoholomorphicAt x)
          (hθ (g⁻¹ • x)))
        (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        (fun g ν ↦ funext fun x ↦ generalizedNormalCauchyRiemannOperator_deckSectionRepresentation
          hJu hne hφ hneφ hinv G (hg g⁻¹) ((ν.contMDiff (g⁻¹ • x)).mdifferentiableAt (by simp)))
        μ hp k :=
  (rfl)

/-- The continuous linear map underlying `TauCeti.generalizedNormalDeckIntertwiningMap` is the
realization of `D_(u ∘ φ)^N`. -/
@[simp]
theorem toContinuousLinearMap_generalizedNormalDeckIntertwiningMap
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber)
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ) :
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    (generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A μ hp
        k).toContinuousLinearMap =
      (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G).sobolevSuccL
        A (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        μ p k := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.toContinuousLinearMap_sobolevIntertwiningMap A _ _ _ _ _ _ μ
    hp k

/-- `TauCeti.generalizedNormalDeckIntertwiningMap` acts on Sobolev sections as the realization of
`D_(u ∘ φ)^N`. -/
@[simp]
theorem generalizedNormalDeckIntertwiningMap_apply
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber)
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)
    (w : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
      SobolevSection A μ p (k + 1)) :
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A μ hp k w =
      (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G).sobolevSuccL
        A (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        μ p k w := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.sobolevIntertwiningMap_apply A _ _ _ _ _ _ μ hp k w

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ)

include hp

/-- **The isotypic blocks of the normal operator are Fredholm.** For a finite group `Γ` of
biholomorphisms of the closed surface `S'` with `φ ∘ g = φ`, a real irreducible representation `σ`
of `Γ` and `1 < p < ∞`, the realization `W^{k+1,p} → W^{k,p}` of `D_(u ∘ φ)^N` restricts to a
Fredholm operator between the `σ`-isotypic components. -/
theorem isFredholm_isotypicMap_generalizedNormalDeckIntertwiningMap [Finite Γ] {U : Type*}
    [AddCommGroup U] [Module ℝ U] (σ : Representation ℝ Γ U) [σ.IsIrreducible]
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    letI X := SobolevSection.representation A (isSmoothSectionMap_deckSectionRepresentation hinv
      (contMDiff_generalizedNormalCompEquiv hJu hne hφ hneφ G)) volume p (k + 1)
    letI : AddCommGroup (X.toRepresentation.isotypicComponent σ) := Submodule.addCommGroup _
    ((generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A volume hp_top k).isotypicMap
        σ).IsFredholm := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.isFredholm_isotypicMap_sobolevIntertwiningMap A _ _ _ _ _ _
    hp hp_top k σ

/-- **The indices of the isotypic blocks of the normal operator add up.** For a finite group `Γ` of
biholomorphisms of the closed surface `S'` with `φ ∘ g = φ`, a complete family `σ i` of real
irreducible representations of `Γ` and `1 < p < ∞`, the index of `D_(u ∘ φ)^N` is the sum of the
indices of its restrictions to the isotypic components. -/
theorem index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_eq_sum_isotypicMap [Finite Γ]
    {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    {σ : ∀ i, Representation ℝ Γ (U i)} (hσ : Representation.IsCompleteIrreducibleFamily σ)
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G).sobolevSuccL
        A (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        volume p k).index =
      ∑ i, ((generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A volume hp_top
        k).isotypicMap (σ i)).index := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_sum_isotypicMap A _ _ _ _ _ _
    hp hp_top k hσ

/-! ### The deck involution -/

section Involution

variable {g : Γ} (hgg : g * g = 1)

include hgg

/-- **The operators `D_(u ∘ φ),±^N` are Fredholm.** For an element `g` with `g * g = 1`, such as the
deck involution of a double cover, the realization `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, of
`D_(u ∘ φ)^N` restricts to Fredholm operators between the sections and `(0,1)`-forms with `g w = w`,
and between those with `g w = -w`. -/
theorem isFredholm_restrictEigenspace_generalizedNormalDeckIntertwiningMap
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    -- `Submodule.addCommGroup` on eigenspaces, given directly: under the local bundle instances
    -- above, instance search for it fails or exceeds the default budget.
    letI {X : Type} [AddCommGroup X] [Module ℝ X] (f : Module.End ℝ X) (c : ℝ) :
      AddCommGroup (f.eigenspace c) := Submodule.addCommGroup _
    letI T := generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A volume hp_top k
    (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).IsFredholm ∧
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).IsFredholm := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.isFredholm_restrictEigenspace_sobolevIntertwiningMap A _ _ _ _ _
    _ hp hp_top k hgg

/-- **The index of the normal operator splits along the deck involution**:
`ind D_(u ∘ φ)^N = ind D_(u ∘ φ),+^N + ind D_(u ∘ φ),-^N`, for the restrictions to the sections and
`(0,1)`-forms with `g w = w` and to those with `g w = -w`, where `g * g = 1`. -/
theorem index_sobolevSuccL_generalizedNormalCauchyRiemannOperator_eq_index_restrictEigenspace_add
    (A : letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
      letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
      FiniteBundleAtlas ℂ S' G (K').Fiber) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
    letI := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
    haveI := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
    -- `Submodule.addCommGroup`, given directly: under the local bundle instances above, instance
    -- search for it, needed by `ContinuousLinearMap.index`, exceeds the default budget.
    letI : AddCommGroup (zeroOneSobolevSections A volume p k) := Submodule.addCommGroup _
    letI {X : Type} [AddCommGroup X] [Module ℝ X] (f : Module.End ℝ X) (c : ℝ) :
      AddCommGroup (f.eigenspace c) := Submodule.addCommGroup _
    letI T := generalizedNormalDeckIntertwiningMap hJu hne hφ hneφ hinv hg G A volume hp_top k
    ((isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJuφ hneφ G).sobolevSuccL
        A (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJuφ hneφ G)
        volume p k).index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).totalSpaceTopology
  let := (generalizedNormalPrebundle hJuφ hneφ).toFiberBundle
  let := (generalizedNormalPrebundle hJuφ hneφ).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  let := VectorBundle.restrictScalars ℝ ℂ G (K').Fiber
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJu hne G
  have := contMDiffVectorBundle_generalizedNormalComplexStructure hJuφ hneφ G
  rw [generalizedNormalDeckIntertwiningMap_eq_sobolevIntertwiningMap]
  exact IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_index_restrictEigenspace_add A _ _ _ _ _
    _ hp hp_top k hgg

end Involution

end TauCeti
