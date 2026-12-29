/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward.BundleMap

/-!
# Bundle morphisms and the normal topology on bundle-valued distribution densities

Let `𝕜` be a field between `ℝ` and `ℂ`, and write `𝓓'_Γ(X; U)` for the space of the `𝕜`-valued
functionals on the tests of a smooth real vector bundle `U → X` with wave front set in a set `Γ` of
covectors, with Hörmander's normal topology (`TauCeti.BundleTest.BundleDensityWaveFrontSpace`).

A smooth bundle map `ϕ` from `V` to `U` over `X` acts on these spaces by transposition,
`T ↦ T ∘ ϕ`, as a continuous linear map `𝓓'_Γ(X; U) → 𝓓'_Γ(X; V)`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapDualCLM`). Indeed the normal topology of the
target is defined by the contractions with the smooth sections `s` of `V`, and the contraction of
`T ∘ ϕ` with `s` is that of `T` with `ϕ s`.

Now let `f : X → Y` be a smooth map proper on a set `C ⊆ X`, `V → Y` a smooth vector bundle and
`ϕ x : V (f x) → U x` a smooth family of linear maps. If `Γ` is a cone of nonzero covectors over
`C`, closed in the complement of the zero section, the pushforward through `ϕ`
(`TauCeti.BundleTest.Pullback.mapPushforward`) is a continuous linear map

`f_*^ϕ : {T ∈ 𝓓'_Γ(X; U) | supp T ⊆ C} →L[𝕜] 𝓓'_{f_* (Γ, C)}(Y; V)`

(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM`), the composite of the action of
`ϕ` with the pushforward of functionals on the tests of `f*V`. For `U = B₁*` and `V = B₂*` it is the
pushforward of distribution densities through a bundle morphism `B₁ → f*B₂`. The target cone
`f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`) depends neither on `T` nor on `ϕ`.

## Main declarations

* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapDualCLM`: the transpose of a smooth bundle map.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM`: the pushforward through a
  bundle morphism along a map proper on a fixed support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {U : X → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U I]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ : Set (TauCeti.CotangentBundle I X)}

namespace TauCeti.BundleTest.BundleDensityWaveFrontSpace

/-! ### Transposes of smooth bundle maps -/

section Map

variable {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (ϕ : ∀ x, V x →ₗ[ℝ] U x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))

/-- **Bundle maps act continuously in the normal topology.** The transpose `T ↦ T ∘ ϕ` of a smooth
bundle map `ϕ` from `V` to `U` (`TauCeti.BundleTest.mapDualCLM`) is a continuous linear map from the
functionals on the tests of `U` with wave front set in `Γ` to the functionals on the tests of `V`
with wave front set in `Γ`, for the normal topologies. -/
def mapDualCLM : BundleDensityWaveFrontSpace G U 𝕜 Γ →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 Γ where
  toFun u := mk (BundleTest.mapDualCLM ϕ hϕ u.toFunctional)
    ((waveFrontSet_mapDualCLM_subset hϕ _).trans u.waveFrontSet_toFunctional_subset)
  map_add' u v := ext (by simp only [map_add, toFunctional_mk])
  map_smul' a u := ext (by simp only [map_smul, mapDualCLM_smul, toFunctional_mk, RingHom.id_apply])
  cont := continuous_iff.2 fun s ↦
    (contractCLM (ContMDiffSection.mapLinearMap ϕ hϕ s)).continuous.congr fun u ↦
      ChartWaveFrontSpace.ext <| by
        rw [toFunctional_contractCLM, toFunctional_contractCLM, toFunctional_mk,
          smulSectionDualCLM_mapDualCLM]

@[simp]
theorem toFunctional_mapDualCLM (u : BundleDensityWaveFrontSpace G U 𝕜 Γ) :
    (mapDualCLM ϕ hϕ u).toFunctional = BundleTest.mapDualCLM ϕ hϕ u.toFunctional :=
  toFunctional_mk _ _

/-- Bundle maps keep the members of `𝓓'_Γ` supported in a set `C`. -/
theorem mapDualCLM_mem_supportedIn {C : Set X} {u : BundleDensityWaveFrontSpace G U 𝕜 Γ}
    (hu : u ∈ supportedIn G U 𝕜 Γ C) : mapDualCLM ϕ hϕ u ∈ supportedIn F V 𝕜 Γ C :=
  mem_supportedIn.2 <| by
    rw [toFunctional_mapDualCLM]
    exact (dsupport_mapDualCLM_subset ϕ hϕ _).trans (mem_supportedIn.1 hu)

end Map

/-! ### The pushforward through a bundle morphism -/

section MapPushforward

variable [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0) {C : Set X}
  {f : C^∞⟮I, X; J, Y⟯} (ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
      (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
  (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)

include hΓ hcone hΓ0 in
/-- **Continuity of the pushforward through a bundle morphism in the normal topology.** Let `f` be
proper on `C`: the part `C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ` be a cone
of nonzero covectors of `X`, closed in the complement of the zero section, whose base points lie in
`C`. Then the pushforward `T ↦ f_*^ϕ T` (`TauCeti.BundleTest.Pullback.mapPushforward`) through a
smooth family of linear maps `ϕ x : V (f x) → U x` is a continuous linear map from the functionals
on the tests of `U` with wave front set in `Γ` and supported in `C` to the functionals on the tests
of `V` with wave front set in the fixed cone `f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`), for
the normal topologies. -/
def mapPushforwardCLM :
    supportedIn G U 𝕜 Γ C →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 (f.covectorPushforward C Γ) :=
  pushforwardCLM hΓ hcone hΓ0 f hC hΓC ∘L
    (mapDualCLM ϕ hϕ ∘L (supportedIn G U 𝕜 Γ C).subtypeL).codRestrict _
      fun u ↦ mapDualCLM_mem_supportedIn ϕ hϕ u.property

include hΓ hcone hΓ0 in
/-- The pushforward `TauCeti.BundleTest.BundleDensityWaveFrontSpace.mapPushforwardCLM` is
`TauCeti.BundleTest.Pullback.mapPushforward`. -/
@[simp]
theorem toFunctional_mapPushforwardCLM (u : supportedIn G U 𝕜 Γ C) :
    (mapPushforwardCLM hΓ hcone hΓ0 ϕ hϕ hC hΓC u).toFunctional =
      Pullback.mapPushforward ϕ hϕ u.val.toFunctional
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) := by
  rw [mapPushforwardCLM, ContinuousLinearMap.comp_apply, toFunctional_pushforwardCLM,
    Pullback.mapPushforward_eq_pushforward]
  congr 1
  -- `rw` does not match the subspace of functionals on the tests of `f*V`, whose fibres are those
  -- of `V` by definition, so the value of the codomain restriction is applied as a term.
  exact (congrArg toFunctional (ContinuousLinearMap.coe_codRestrict_apply
    (mapDualCLM ϕ hϕ ∘L (supportedIn G U 𝕜 Γ C).subtypeL) _ _ u)).trans <| by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toFunctional_mapDualCLM]

end MapPushforward

end TauCeti.BundleTest.BundleDensityWaveFrontSpace
