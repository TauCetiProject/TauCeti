/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pushforward.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward
public import TauCeti.Topology.Maps.Proper.CompactlyGenerated

/-!
# Continuity of the pushforward through a bundle morphism in the normal topology

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, `B₁ → X` and `B₂ → Y` smooth real vector bundles of finite rank, and
`A : B₁ → f*B₂` a smooth bundle morphism. A distribution density `T` on `X` with values in `B₁` is
pushed forward to a distribution density on `Y` with values in `B₂` by applying `A` first and then
pushing forward along `f`, when `f` is proper on the support of `T`. On the test side, `A` is a
smooth family of linear maps `ϕ x : V (f x) → U x`, with `V = B₂*` and `U = B₁*`, namely
`τ ↦ τ ∘ A x`, and the pushforward is `f_*^ϕ T = f_* (T ∘ ϕ)`
(`TauCeti.BundleTest.Pullback.mapPushforward`). The bundles `U` and `V` need not be dual bundles.

This file proves that both steps are continuous for the normal topologies of Hörmander's spaces
`𝓓'_Γ` of functionals on bundle tests with wave front set in `Γ`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace`), with values in a field `𝕜` between `ℝ` and `ℂ`:

* a smooth bundle map `ϕ : V₁ → V₂` over a manifold `M` gives a continuous linear map `T ↦ T ∘ ϕ`
  from `𝓓'_Γ(M; V₂)` to `𝓓'_Γ(M; V₁)`, for every set `Γ` of covectors
  (`TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM`);
* if `f` is proper on `C` and `Γ` is a cone of nonzero covectors over `C`, closed in the complement
  of the zero section, then

  `f_*^ϕ : {T ∈ 𝓓'_Γ(X; U) | supp T ⊆ C} →L[𝕜] 𝓓'_{f_* (Γ, C)}(Y; V)`

  is continuous (`TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM`).

The target cone `f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`) depends neither on `T` nor on `ϕ`.
It contains the covectors `(f x, η)`, `x ∈ C`, `η ≠ 0`, with `η ∘ D f(x) = 0`.

The pushforwards compose: for a second smooth map `g : Y → Z` and a smooth family
`ψ y : V' (g y) → V y`, pushing forward through `ϕ` along `f` and then through `ψ` along `g` is, as
a continuous linear map between Hörmander's spaces, the pushforward along `g ∘ f` through
`x ↦ ϕ x ∘ ψ (f x)`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.inclusionCLM_comp_mapPushforwardCLM_comp`).

## The argument

The normal topology is defined by the contractions `⟨T, s⟩ : φ ↦ T (φ s)` with smooth sections `s`.
Contracting `T ∘ ϕ` with `s` is contracting `T` with the smooth section `ϕ s`, which is continuous
in `T`. Bundle maps enlarge neither supports nor wave front sets, so `T ↦ T ∘ ϕ` maps the
functionals of `𝓓'_Γ(X; U)` supported in `C` to those of `𝓓'_Γ(X; f*V)` supported in `C`, where the
pushforward `TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM` is continuous.

## Main declarations

* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM`: precomposition with a smooth
  bundle map, with `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM_id` and
  `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM_precompMapCLM`.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapSupportedInCLM`: the same map on the
  functionals supported in a fixed set.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM`: the pushforward through a
  bundle morphism, along a map proper on a fixed support.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardSupportedInCLM`: the same
  pushforward, with the support of its values.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.inclusionCLM_comp_mapPushforwardCLM_comp`:
  functoriality.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti.BundleTest.BundleDensityWaveFrontSpace

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### Precomposition with a smooth bundle map -/

section Precomp

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {Γ Γ' : Set (CotangentBundle I M)} {C : Set M}
  (ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))

/-- **Precomposition with a smooth bundle map is continuous in the normal topology.** For a smooth
bundle map `ϕ` from `V₁` to `V₂`, the map `T ↦ T ∘ ϕ` is a continuous linear map from the
functionals on the tests of `V₂` with wave front set in `Γ` to those on the tests of `V₁`. The set
`Γ` is arbitrary. For `V₁ = B₂*`, `V₂ = B₁*` and `ϕ x τ = τ ∘ A x` this is the action of a smooth
bundle map `A` from `B₁` to `B₂` on the distribution densities with values in `B₁`. -/
def precompMapCLM :
    BundleDensityWaveFrontSpace F₂ V₂ 𝕜 Γ →L[𝕜] BundleDensityWaveFrontSpace F₁ V₁ 𝕜 Γ where
  toFun u := mk ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional) <| by
    -- `T ∘ ϕ` is the transpose of the local operator `s ↦ ϕ s` on smooth sections.
    have h : (mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional =
        localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
          ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) u.toFunctional := by
      ext s
      rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, localOperatorDualCLM_apply,
        mapCLM_eq_localOperatorCLM]
    rw [h]
    exact (waveFrontSet_localOperatorDualCLM_mapLinearMap_subset hϕ _).trans
      u.waveFrontSet_toFunctional_subset
  map_add' u v := ext (by simp only [map_add, toFunctional_mk])
  map_smul' a u := ext (by
    simp only [map_smul, ContinuousLinearMap.precompCompactConvergenceCLM_smul, toFunctional_mk,
      RingHom.id_apply])
  cont := continuous_iff.2 fun s ↦
    (contractCLM (ContMDiffSection.mapLinearMap ϕ hϕ s)).continuous.congr fun u ↦
      ChartWaveFrontSpace.ext (by
        simp only [toFunctional_contractCLM, toFunctional_mk,
          smulSectionDualCLM_precompCompactConvergenceCLM_mapCLM])

/-- The functional underlying `precompMapCLM ϕ hϕ u` is `T ∘ ϕ`, for the functional `T` of `u`. -/
@[simp]
theorem toFunctional_precompMapCLM (u : BundleDensityWaveFrontSpace F₂ V₂ 𝕜 Γ) :
    (precompMapCLM ϕ hϕ u).toFunctional =
      (mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional :=
  toFunctional_mk _ _

/-- **Contracting `T ∘ ϕ` with a section** `s` of `V₁` is contracting `T` with the section `ϕ s` of
`V₂`. -/
theorem contractCLM_precompMapCLM (s : Cₛ^∞⟮I; F₁, V₁⟯)
    (u : BundleDensityWaveFrontSpace F₂ V₂ 𝕜 Γ) :
    contractCLM s (precompMapCLM ϕ hϕ u) =
      contractCLM (ContMDiffSection.mapLinearMap ϕ hϕ s) u :=
  ChartWaveFrontSpace.ext (by
    simp only [toFunctional_contractCLM, toFunctional_precompMapCLM,
      smulSectionDualCLM_precompCompactConvergenceCLM_mapCLM])

/-- Precomposition with a bundle map commutes with the inclusions `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`. -/
theorem precompMapCLM_inclusionCLM (h : Γ ⊆ Γ') (u : BundleDensityWaveFrontSpace F₂ V₂ 𝕜 Γ) :
    precompMapCLM ϕ hϕ (inclusionCLM h u) = inclusionCLM h (precompMapCLM ϕ hϕ u) :=
  ext (by simp only [toFunctional_precompMapCLM, toFunctional_inclusionCLM])

/-- Precomposition with the identity bundle map is the identity. -/
@[simp]
theorem precompMapCLM_id (u : BundleDensityWaveFrontSpace F₁ V₁ 𝕜 Γ) :
    precompMapCLM (fun x ↦ (LinearMap.id : V₁ x →ₗ[ℝ] V₁ x)) contMDiff_id u = u := by
  refine ext ?_
  ext s
  rw [toFunctional_precompMapCLM, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    mapCLM_id]

/-- Precomposing with `ψ` and then with `ϕ` is precomposing with the family `x ↦ ψ x ∘ ϕ x`. -/
theorem precompMapCLM_precompMapCLM {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    [FiniteDimensional ℝ F₃] {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
    [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
    [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ I]
    (ψ : ∀ x, V₂ x →ₗ[ℝ] V₃ x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₃)) ∞
      (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₃ V₃)))
    (u : BundleDensityWaveFrontSpace F₃ V₃ 𝕜 Γ) :
    precompMapCLM ϕ hϕ (precompMapCLM ψ hψ u) =
      precompMapCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) u := by
  refine ext ?_
  ext s
  simp only [toFunctional_precompMapCLM,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  exact congrArg _ (mapCLM_mapCLM ϕ hϕ ψ hψ s)

/-- Precomposition with a smooth bundle map `ϕ` from `V₁` to `V₂`, as a continuous linear map
between the functionals of `𝓓'_Γ` supported in a fixed set `C`: the support of `T ∘ ϕ` lies in that
of `T`. -/
def precompMapSupportedInCLM :
    supportedIn F₂ V₂ 𝕜 Γ C →L[𝕜] supportedIn F₁ V₁ 𝕜 Γ C :=
  (precompMapCLM ϕ hϕ).restrict fun u hu ↦ mem_supportedIn.2 <| by
    rw [toFunctional_precompMapCLM]
    exact (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ _).trans (mem_supportedIn.1 hu)

@[simp]
theorem coe_precompMapSupportedInCLM (u : supportedIn F₂ V₂ 𝕜 Γ C) :
    (precompMapSupportedInCLM ϕ hϕ u : BundleDensityWaveFrontSpace F₁ V₁ 𝕜 Γ) =
      precompMapCLM ϕ hϕ u :=
  (rfl)

end Precomp

/-! ### The pushforward through a bundle morphism -/

section MapPushforward

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {U : X → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]
  {Γ : Set (CotangentBundle I X)} {C : Set X}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  {f : C^∞⟮I, X; J, Y⟯} (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
      (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
  (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)

/-- **Continuity of the pushforward through a bundle morphism in the normal topology.** Let `f` be
proper on `C`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ` be a cone
of nonzero covectors of `X`, closed in the complement of the zero section, whose base points lie in
`C`, and let `ϕ x : V (f x) → U x` be a smooth family of linear maps. Then the pushforward
`T ↦ f_*^ϕ T` (`TauCeti.BundleTest.Pullback.mapPushforward`) is a continuous linear map from the
functionals on the tests of `U` with wave front set in `Γ` and supported in `C` to the functionals
on the tests of `V` with wave front set in the fixed cone `f_* (Γ, C)`
(`ContMDiffMap.covectorPushforward`), for the normal topologies.

For `U = B₁*`, `V = B₂*` and the transposes `ϕ x τ = τ ∘ A x` of a bundle morphism `A : B₁ → f*B₂`
(`Bundle.Pullback.precompAlong`), it pushes the distribution densities on `X` with values in `B₁`
forward to distribution densities on `Y` with values in `B₂`. -/
def mapPushforwardCLM :
    supportedIn G U 𝕜 Γ C →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 (f.covectorPushforward C Γ) :=
  pushforwardCLM hΓ hcone hΓ0 f hC hΓC ∘L precompMapSupportedInCLM ϕ hϕ

/-- The pushforward through `ϕ` is the pushforward along `f` of the precomposition with `ϕ`. -/
theorem mapPushforwardCLM_apply (u : supportedIn G U 𝕜 Γ C) :
    mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u =
      pushforwardCLM hΓ hcone hΓ0 f hC hΓC (precompMapSupportedInCLM ϕ hϕ u) :=
  (rfl)

/-- The pushforward `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM` is
`TauCeti.BundleTest.Pullback.mapPushforward`. -/
@[simp]
theorem toFunctional_mapPushforwardCLM (u : supportedIn G U 𝕜 Γ C) :
    (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u).toFunctional =
      Pullback.mapPushforward ϕ hϕ u.val.toFunctional
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) := by
  rw [mapPushforwardCLM_apply, toFunctional_pushforwardCLM, Pullback.mapPushforward_eq_pushforward]
  simp only [coe_precompMapSupportedInCLM, toFunctional_precompMapCLM]

/-- Through the identity maps of the fibres `(f*V) x = V (f x)`, the pushforward is the pushforward
`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM` of functionals on the tests of
`f*V`. -/
theorem mapPushforwardCLM_linearMapId :
    mapPushforwardCLM (𝕜 := 𝕜) (F := F) (V := V) (G := F) (U := (ContinuousMap.ofClass f) *ᵖ V)
        (f := f) hΓ hcone hΓ0 (fun _ ↦ LinearMap.id) contMDiff_id hC hΓC =
      pushforwardCLM hΓ hcone hΓ0 f hC hΓC := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  rw [toFunctional_mapPushforwardCLM, toFunctional_pushforwardCLM,
    Pullback.mapPushforward_linearMapId_eq_pushforward]

/-- **A bundle map over `X` applied first.** For a smooth bundle map `ψ` from `U` to `U'` over `X`,
pushing `T ∘ ψ` forward through `ϕ` is pushing `T` forward through the family `x ↦ ψ x ∘ ϕ x`. -/
theorem mapPushforwardCLM_precompMapSupportedInCLM {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] {U' : X → Type*} [∀ x, AddCommGroup (U' x)]
    [∀ x, Module ℝ (U' x)] [∀ x, TopologicalSpace (U' x)] [TopologicalSpace (TotalSpace G' U')]
    [FiberBundle G' U'] [VectorBundle ℝ G' U'] [ContMDiffVectorBundle ∞ G' U' I]
    (ψ : ∀ x, U x →ₗ[ℝ] U' x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace G U ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' U')))
    (u : supportedIn G' U' 𝕜 Γ C) :
    mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC (precompMapSupportedInCLM ψ hψ u) =
      mapPushforwardCLM hΓ hcone hΓ0 (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) hC hΓC u := by
  refine ext ?_
  simp only [toFunctional_mapPushforwardCLM, coe_precompMapSupportedInCLM,
    toFunctional_precompMapCLM]
  exact Pullback.mapPushforward_precompCompactConvergenceCLM_mapCLM ϕ hϕ ψ hψ _

/-- **Naturality in the bundle over `Y`.** For a smooth bundle map `α` from `V₀` to `V` over `Y`,
precomposing `f_*^ϕ T` with `α` is pushing `T` forward through the family
`β x = ϕ x ∘ α (f x)`. -/
theorem precompMapCLM_mapPushforwardCLM {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] {V₀ : Y → Type*} [∀ y, AddCommGroup (V₀ y)] [∀ y, Module ℝ (V₀ y)]
    [∀ y, TopologicalSpace (V₀ y)] [TopologicalSpace (TotalSpace F₀ V₀)] [FiberBundle F₀ V₀]
    [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ J] {α : ∀ y, V₀ y →ₗ[ℝ] V y}
    (hα : ContMDiff (J.prod 𝓘(ℝ, F₀)) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F₀ V₀ ↦ (⟨p.proj, α p.proj p.snd⟩ : TotalSpace F V)))
    {β : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V₀) x →ₗ[ℝ] U x}
    (hβϕα : ∀ x (v : V₀ (f x)), β x v = ϕ x (α (f x) v)) (u : supportedIn G U 𝕜 Γ C) :
    precompMapCLM α hα (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u) =
      mapPushforwardCLM hΓ hcone hΓ0 β (Bundle.Pullback.contMDiff_fiberwise_comp
        (φ := fun y ↦ α y) hα (ContinuousMap.ofClass f) f.contMDiff hϕ hβϕα) hC hΓC u := by
  refine ext ?_
  simp only [toFunctional_precompMapCLM, toFunctional_mapPushforwardCLM]
  exact Pullback.precompCompactConvergenceCLM_mapCLM_mapPushforward ϕ hϕ hα hβϕα _

/-- **The pushforward through a bundle morphism, with the support of its values.** The pushforward
`TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM` along a map `f` proper on `C`, as
a continuous linear map from the functionals of `𝓓'_Γ(X; U)` supported in `C` to those of
`𝓓'_{f_* (Γ, C)}(Y; V)` supported in `f(C)`. In this form it can be followed by the pushforward
along a map proper on `f(C)`. -/
def mapPushforwardSupportedInCLM :
    supportedIn G U 𝕜 Γ C →L[𝕜] supportedIn F V 𝕜 (f.covectorPushforward C Γ) (f '' C) :=
  (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC).codRestrict _ fun u ↦ mem_supportedIn.2 <| by
    rw [toFunctional_mapPushforwardCLM]
    exact (Pullback.dsupport_mapPushforward_subset ϕ hϕ _).trans
      (image_mono (mem_supportedIn.1 u.property))

@[simp]
theorem coe_mapPushforwardSupportedInCLM (u : supportedIn G U 𝕜 Γ C) :
    (mapPushforwardSupportedInCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u :
        BundleDensityWaveFrontSpace F V 𝕜 (f.covectorPushforward C Γ)) =
      mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u :=
  (rfl)

/-! ### Functoriality -/

variable {E'' H'' Z : Type*}
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H'' Z] [T2Space Z] [IsManifold K ∞ Z] [LindelofSpace Z]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)]
  [∀ z, TopologicalSpace (V' z)] [TopologicalSpace (TotalSpace F' V')]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' K]

/-- **Functoriality of the pushforward through bundle morphisms in the normal topologies.** Let
`f : X → Y` and `g : Y → Z` be smooth maps, let `g ∘ f` be proper on `C`, so that `f` is proper on
`C` and `g` is proper on `f(C)`, and let every covector of `Γ` lie over `C`. Let
`ϕ x : V (f x) → U x` and `ψ y : V' (g y) → V y` be smooth families of linear maps, and
`θ x = ϕ x ∘ ψ (f x)`. Then
`g_*^ψ ∘ f_*^ϕ = (g ∘ f)_*^θ` as continuous linear maps from the functionals of `𝓓'_Γ(X; U)`
supported in `C` to `𝓓'_{(g ∘ f)_* (Γ, C)}(Z; V')`. The left side takes values in
`𝓓'_{g_* (f_* (Γ, C), f(C))}(Z; V')`, which is the same space by
`ContMDiffMap.covectorPushforward_comp`. -/
theorem inclusionCLM_comp_mapPushforwardCLM_comp {g : C^∞⟮J, Y; K, Z⟯}
    (ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ V') y →ₗ[ℝ] V y)
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F' ((ContinuousMap.ofClass g) *ᵖ V') ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F V)))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') x →ₗ[ℝ] U x}
    (hθϕψ : ∀ x (v : V' (g (f x))), θ x v = ϕ x (ψ (f x) v))
    (hgfC : ∀ L : Set Z, IsCompact L → IsCompact (C ∩ g.comp f ⁻¹' L))
    (hC : ∀ L : Set Y, IsCompact L → IsCompact (C ∩ f ⁻¹' L) := fun _ ↦
      f.contMDiff.continuous.continuousOn.isCompact_inter_preimage_of_comp
        g.contMDiff.continuous hgfC)
    (hfC : ∀ L : Set Z, IsCompact L → IsCompact (f '' C ∩ g ⁻¹' L) := fun _ ↦
      f.contMDiff.continuous.continuousOn.isCompact_image_inter_preimage_of_comp hgfC) :
    inclusionCLM (ContMDiffMap.covectorPushforward_comp (by simp) g f C Γ).ge ∘L
      mapPushforwardCLM (𝕜 := 𝕜) (ContMDiffMap.isOpen_diff_covectorPushforward (by simp) hΓ hC)
        (fun _ hp _ ht ↦ ContMDiffMap.smul_mem_covectorPushforward hcone hp ht)
        (fun _ hp ↦ ContMDiffMap.ne_zero_of_mem_covectorPushforward hΓ0 hp) ψ hψ hfC
        (fun _ hp ↦ ContMDiffMap.proj_mem_image_of_mem_covectorPushforward hp) ∘L
      mapPushforwardSupportedInCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC =
    mapPushforwardCLM hΓ hcone hΓ0 θ (Bundle.Pullback.contMDiff_fiberwise_comp_comp g f f.contMDiff
      (ψ := fun y ↦ ψ y) hψ (φ := fun x ↦ ϕ x) hϕ hθϕψ) hgfC hΓC := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  simp only [ContinuousLinearMap.comp_apply, toFunctional_inclusionCLM,
    toFunctional_mapPushforwardCLM, coe_mapPushforwardSupportedInCLM]
  exact Pullback.mapPushforward_mapPushforward hϕ hψ hθϕψ _

end MapPushforward

end TauCeti.BundleTest.BundleDensityWaveFrontSpace
