/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Pushforward

/-!
# Continuity of the pushforward through a morphism of complex bundles in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, let `U → X` and `V → Y` be smooth complex vector bundles of finite rank, and
let `ϕ x : V (f x) → U x` be a smooth family of complex-linear maps. For `U = B₁*`, `V = B₂*` such a
family is given by the transposes `τ ↦ τ ∘ A x` of a morphism `A : B₁ → f*B₂` of complex bundles.
Hörmander's space `𝓓'_Γ(X; U)` of a complex bundle
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace`) consists of the real functionals `T` on
the tests of `U` whose complex-linear extension `T_ℂ` has wave front set in `Γ`; for `U = B₁*` these
are the distribution densities on `X` with values in `B₁`.

This file proves that the pushforward `f_*^ϕ T = f_* (T ∘ ϕ)`
(`TauCeti.BundleTest.Pullback.mapPushforward`) is a continuous complex-linear map for the normal
topologies,

`f_*^ϕ : {T ∈ 𝓓'_Γ(X; U) | supp T ⊆ C} →L[ℂ] 𝓓'_{f_* (Γ, C)}(Y; V)`,

when `f` is proper on `C` and `Γ` is a cone of nonzero covectors over `C`, closed in the complement
of the zero section (`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mapPushforwardCLM`), and
that these pushforwards compose
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.inclusionCLM_comp_mapPushforwardCLM_comp`).
The first step, precomposition with a complex-linear smooth bundle map over a manifold, is
continuous on `𝓓'_Γ` for every `Γ`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapCLM`).

The topology of the spaces of a complex bundle is induced by `T ↦ T_ℂ` from that of the
complex-valued functionals on the tests of the underlying real bundle. Since `ϕ` is complex-linear,
`(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ`
(`TauCeti.BundleTest.extendComplexCLM_precompCompactConvergenceCLM_mapCLM`), so the continuity of
`T ↦ T ∘ ϕ` follows from that of
`TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM` with values in `ℂ`. As for the
pushforward along `f` alone, `Γ` need not be symmetric under `ξ ↦ -ξ`.

## Main declarations

* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapCLM` and
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapSupportedInCLM`: precomposition
  with a complex-linear smooth bundle map, on `𝓓'_Γ` and on its members supported in a set.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mapPushforwardCLM` and
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mapPushforwardSupportedInCLM`: the
  pushforward through a morphism of complex bundles, without and with the support of its values.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.inclusionCLM_comp_mapPushforwardCLM_comp`:
  functoriality.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles) and
  Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle CompactConvergenceCLM Set
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace

/-! ### Precomposition with a complex-linear smooth bundle map -/

section Precomp

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)]
  [∀ x, IsScalarTower ℝ ℂ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)]
  [∀ x, IsScalarTower ℝ ℂ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [VectorBundle ℂ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {Γ : Set (CotangentBundle I M)} {C : Set M}
  (ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))
  (hϕI : ∀ x v, ϕ x (Complex.I • v) = Complex.I • ϕ x v)

include hϕI in
/-- The functional `(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ` is that of the precomposition of `T_ℂ` with `ϕ` on
Hörmander's space of complex-valued functionals. -/
private theorem extendComplexCLM_precomp_toFunctional
    (u : ComplexBundleDensityWaveFrontSpace F₂ V₂ Γ) :
    extendComplexCLM ((mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional) =
      (BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ
        u.toBundleDensityWaveFrontSpace).toFunctional := by
  rw [extendComplexCLM_precompCompactConvergenceCLM_mapCLM hϕ hϕI,
    BundleDensityWaveFrontSpace.toFunctional_precompMapCLM,
    toFunctional_toBundleDensityWaveFrontSpace]

/-- **Precomposition with a complex-linear smooth bundle map is continuous in the normal topology.**
For a smooth family of complex-linear maps `ϕ x : V₁ x → V₂ x`, the map `T ↦ T ∘ ϕ` is a continuous
complex-linear map from `𝓓'_Γ(M; V₂)` to `𝓓'_Γ(M; V₁)`. For `V₁ = B₂*`, `V₂ = B₁*` and
`ϕ x τ = τ ∘ A x` this is the action of a smooth map `A` of complex bundles from `B₁` to `B₂` on the
distribution densities with values in `B₁`. -/
def precompMapCLM :
    ComplexBundleDensityWaveFrontSpace F₂ V₂ Γ →L[ℂ] ComplexBundleDensityWaveFrontSpace F₁ V₁ Γ :=
  clmOfToBundleDensityWaveFrontSpaceEq
    (fun u ↦ mk ((mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional)
      (extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI u ▸
        BundleDensityWaveFrontSpace.waveFrontSet_toFunctional_subset _))
    (BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ ∘L toBundleDensityWaveFrontSpace) fun u ↦
      BundleDensityWaveFrontSpace.ext (by
        rw [toFunctional_toBundleDensityWaveFrontSpace, toFunctional_mk,
          extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI, ContinuousLinearMap.comp_apply])

/-- The functional underlying `precompMapCLM ϕ hϕ hϕI u` is `T ∘ ϕ`, for the functional `T` of
`u`. -/
@[simp]
theorem toFunctional_precompMapCLM (u : ComplexBundleDensityWaveFrontSpace F₂ V₂ Γ) :
    (precompMapCLM ϕ hϕ hϕI u).toFunctional =
      (mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional := by
  rw [precompMapCLM, coe_clmOfToBundleDensityWaveFrontSpaceEq, toFunctional_mk]

/-- Precomposition with a complex-linear bundle map commutes with `T ↦ T_ℂ`:
`(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ`. -/
@[simp]
theorem toBundleDensityWaveFrontSpace_precompMapCLM
    (u : ComplexBundleDensityWaveFrontSpace F₂ V₂ Γ) :
    (precompMapCLM ϕ hϕ hϕI u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ u.toBundleDensityWaveFrontSpace :=
  BundleDensityWaveFrontSpace.ext (by
    rw [toFunctional_toBundleDensityWaveFrontSpace, toFunctional_precompMapCLM,
      extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI])

/-- Precomposition with a complex-linear smooth bundle map `ϕ` from `V₁` to `V₂`, as a continuous
complex-linear map between the members of `𝓓'_Γ` supported in a fixed set `C`: the support of
`T ∘ ϕ` lies in that of `T`. -/
def precompMapSupportedInCLM : supportedIn F₂ V₂ Γ C →L[ℂ] supportedIn F₁ V₁ Γ C :=
  (precompMapCLM ϕ hϕ hϕI).restrict fun u hu ↦ mem_supportedIn.2 <| by
    rw [toFunctional_precompMapCLM]
    exact (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ _).trans (mem_supportedIn.1 hu)

@[simp]
theorem coe_precompMapSupportedInCLM (u : supportedIn F₂ V₂ Γ C) :
    (precompMapSupportedInCLM ϕ hϕ hϕI u : ComplexBundleDensityWaveFrontSpace F₁ V₁ Γ) =
      precompMapCLM ϕ hϕ hϕI u :=
  (rfl)

end Precomp

/-! ### The pushforward through a morphism of complex bundles -/

section MapPushforward

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {U : X → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, Module ℂ (U x)]
  [∀ x, IsScalarTower ℝ ℂ (U x)] [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [VectorBundle ℂ G U] [ContMDiffVectorBundle ∞ G U I]
  {Γ : Set (CotangentBundle I X)} {C : Set X}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  {f : C^∞⟮I, X; J, Y⟯} (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
      (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
  (hϕI : ∀ x v, ϕ x (Complex.I • v) = Complex.I • ϕ x v)
  (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)

/-- **Continuity of the pushforward through a morphism of complex bundles in the normal topology.**
Let `f` be proper on `C`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let
`Γ` be a cone of nonzero covectors of `X`, closed in the complement of the zero section, whose base
points lie in `C`, and let `ϕ x : V (f x) → U x` be a smooth family of complex-linear maps. Then the
pushforward `T ↦ f_*^ϕ T` (`TauCeti.BundleTest.Pullback.mapPushforward`) is a continuous
complex-linear map from the members of `𝓓'_Γ(X; U)` supported in `C` to `𝓓'_{f_* (Γ, C)}(Y; V)`, for
the normal topologies of the spaces of a complex bundle. -/
def mapPushforwardCLM :
    supportedIn G U Γ C →L[ℂ]
      ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ) :=
  pushforwardCLM hΓ hcone hΓ0 f hC hΓC ∘L precompMapSupportedInCLM ϕ hϕ hϕI

/-- The pushforward through `ϕ` is the pushforward along `f` of the precomposition with `ϕ`. -/
theorem mapPushforwardCLM_apply (u : supportedIn G U Γ C) :
    mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC u =
      pushforwardCLM hΓ hcone hΓ0 f hC hΓC (precompMapSupportedInCLM ϕ hϕ hϕI u) :=
  (rfl)

/-- The functional underlying the pushforward is `f_*^ϕ T`. -/
@[simp]
theorem toFunctional_mapPushforwardCLM (u : supportedIn G U Γ C) :
    (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC u).toFunctional =
      Pullback.mapPushforward ϕ hϕ u.val.toFunctional
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) := by
  rw [mapPushforwardCLM_apply, toFunctional_pushforwardCLM, Pullback.mapPushforward_eq_pushforward]
  simp only [coe_precompMapSupportedInCLM, toFunctional_precompMapCLM]

/-- The pushforward through a morphism of complex bundles commutes with `T ↦ T_ℂ` on Hörmander's
spaces: `(f_*^ϕ T)_ℂ = f_*^ϕ (T_ℂ)`, where the right-hand side is the pushforward of complex-valued
functionals on the tests of the underlying real bundle. -/
@[simp]
theorem toBundleDensityWaveFrontSpace_mapPushforwardCLM (u : supportedIn G U Γ C) :
    (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC
        (supportedInToBundleDensityWaveFrontSpace G U Γ C u) := by
  refine BundleDensityWaveFrontSpace.ext ?_
  rw [toFunctional_toBundleDensityWaveFrontSpace, toFunctional_mapPushforwardCLM,
    BundleDensityWaveFrontSpace.toFunctional_mapPushforwardCLM,
    Pullback.extendComplexCLM_mapPushforward hϕ hϕI]
  simp only [coe_supportedInToBundleDensityWaveFrontSpace,
    toFunctional_toBundleDensityWaveFrontSpace]

/-- **The pushforward through a morphism of complex bundles, with the support of its values.** The
pushforward `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mapPushforwardCLM` along a map
`f` proper on `C`, as a continuous complex-linear map from the members of `𝓓'_Γ(X; U)` supported in
`C` to those of `𝓓'_{f_* (Γ, C)}(Y; V)` supported in `f(C)`. In this form it can be followed by the
pushforward along a map proper on `f(C)`. -/
def mapPushforwardSupportedInCLM :
    supportedIn G U Γ C →L[ℂ] supportedIn F V (f.covectorPushforward C Γ) (f '' C) :=
  (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC).codRestrict _ fun u ↦ mem_supportedIn.2 <| by
    rw [toFunctional_mapPushforwardCLM]
    exact (Pullback.dsupport_mapPushforward_subset ϕ hϕ _).trans
      (image_mono (mem_supportedIn.1 u.property))

@[simp]
theorem coe_mapPushforwardSupportedInCLM (u : supportedIn G U Γ C) :
    (mapPushforwardSupportedInCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC u :
        ComplexBundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ)) =
      mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC u :=
  (rfl)

/-! ### Functoriality -/

variable {E'' H'' Z : Type*}
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H'' Z] [T2Space Z] [IsManifold K ∞ Z] [LindelofSpace Z]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, Module ℂ (V' z)]
  [∀ z, IsScalarTower ℝ ℂ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [VectorBundle ℂ F' V'] [ContMDiffVectorBundle ∞ F' V' K]

/-- **Functoriality of the pushforward through morphisms of complex bundles in the normal
topologies.** Let `f : X → Y` and `g : Y → Z` be smooth maps, let `g ∘ f` be proper on `C`, so that
`f` is proper on `C` and `g` is proper on `f(C)`, and let every covector of `Γ` lie over `C`. Let
`ϕ x : V (f x) → U x` and `ψ y : V' (g y) → V y` be smooth families of complex-linear maps, and
`θ x = ϕ x ∘ ψ (f x)`. Then `g_*^ψ ∘ f_*^ϕ = (g ∘ f)_*^θ` as continuous complex-linear maps from the
members of `𝓓'_Γ(X; U)` supported in `C` to `𝓓'_{(g ∘ f)_* (Γ, C)}(Z; V')`. The left side takes
values in `𝓓'_{g_* (f_* (Γ, C), f(C))}(Z; V')`, which is the same space by
`ContMDiffMap.covectorPushforward_comp`. -/
theorem inclusionCLM_comp_mapPushforwardCLM_comp {g : C^∞⟮J, Y; K, Z⟯}
    (ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ V') y →ₗ[ℝ] V y)
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F' ((ContinuousMap.ofClass g) *ᵖ V') ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F V)))
    (hψI : ∀ y v, ψ y (Complex.I • v) = Complex.I • ψ y v)
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') x →ₗ[ℝ] U x}
    (hθϕψ : ∀ x (v : V' (g (f x))), θ x v = ϕ x (ψ (f x) v))
    (hgfC : ∀ L : Set Z, IsCompact L → IsCompact (C ∩ g.comp f ⁻¹' L))
    (hC : ∀ L : Set Y, IsCompact L → IsCompact (C ∩ f ⁻¹' L) := fun _ ↦
      f.contMDiff.continuous.continuousOn.isCompact_inter_preimage_of_comp
        g.contMDiff.continuous hgfC)
    (hfC : ∀ L : Set Z, IsCompact L → IsCompact (f '' C ∩ g ⁻¹' L) := fun _ ↦
      f.contMDiff.continuous.continuousOn.isCompact_image_inter_preimage_of_comp hgfC)
    (hθI : ∀ x v, θ x (Complex.I • v) = Complex.I • θ x v := fun x v ↦
      (hθϕψ x _).trans ((congrArg (ϕ x) (hψI (f x) v)).trans
        ((hϕI x _).trans (congrArg (Complex.I • ·) (hθϕψ x v).symm)))) :
    inclusionCLM (ContMDiffMap.covectorPushforward_comp (by simp) g f C Γ).ge ∘L
      mapPushforwardCLM (ContMDiffMap.isOpen_diff_covectorPushforward (by simp) hΓ hC)
        (fun _ hp _ ht ↦ ContMDiffMap.smul_mem_covectorPushforward hcone hp ht)
        (fun _ hp ↦ ContMDiffMap.ne_zero_of_mem_covectorPushforward hΓ0 hp) ψ hψ hψI hfC
        (fun _ hp ↦ ContMDiffMap.proj_mem_image_of_mem_covectorPushforward hp) ∘L
      mapPushforwardSupportedInCLM hΓ hcone hΓ0 ϕ hϕ hϕI hC hΓC =
    mapPushforwardCLM hΓ hcone hΓ0 θ (Bundle.Pullback.contMDiff_fiberwise_comp_comp g f f.contMDiff
      (ψ := fun y ↦ ψ y) hψ (φ := fun x ↦ ϕ x) hϕ hθϕψ) hθI hgfC hΓC := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  simp only [ContinuousLinearMap.comp_apply, toFunctional_inclusionCLM,
    toFunctional_mapPushforwardCLM, coe_mapPushforwardSupportedInCLM]
  exact Pullback.mapPushforward_mapPushforward hϕ hψ hθϕψ _

end MapPushforward

end TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace
