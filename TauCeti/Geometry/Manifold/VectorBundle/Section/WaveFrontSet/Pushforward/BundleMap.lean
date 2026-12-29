/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward

/-!
# The wave front set of a pushforward through a bundle morphism

Let `f : X → Y` be a smooth map of manifolds without boundary, `U → X` and `V → Y` smooth real
vector bundles of finite rank and `ϕ x : V (f x) → U x` a smooth family of linear maps. A functional
`T` on the tests of `U`, with values in a field between `ℝ` and `ℂ`, is pushed forward through `ϕ`
along `f`, when `f` is proper on its support, to a functional `f_*^ϕ T` on the tests of `V`
(`TauCeti.BundleTest.Pullback.mapPushforward`). For `U = B₁*` and `V = B₂*`, this is the pushforward
of distribution densities with values in `B₁` to distribution densities with values in `B₂` through
a bundle morphism `B₁ → f*B₂`.

The bundle morphism does not enlarge the wave front set, so `f_*^ϕ T` obeys the same bound as the
pushforward of scalar distribution densities: every covector `(y, η)` in its wave front set lies
over a point `x ∈ supp T` with `f x = y`, at which either `η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies
in the wave front set of `T` (`TauCeti.BundleTest.Pullback.waveFrontSet_mapPushforward_subset`). The
first case does not occur where the differential of `f` is surjective, and the bound is contained in
a cone depending only on a set containing the support of `T` and a cone containing its wave front
set (`ContMDiffMap.covectorPushforward`).

## Main declarations

* `TauCeti.BundleTest.waveFrontSet_mapDualCLM_subset`: `WF(T ∘ ϕ) ⊆ WF(T)`.
* `TauCeti.BundleTest.Pullback.waveFrontSet_mapPushforward_subset`: the bound for `f_*^ϕ T`.
* `TauCeti.BundleTest.Pullback.waveFrontSet_mapPushforward_subset_of_surjective`: the bound where
  the differential of `f` is surjective.
* `TauCeti.BundleTest.Pullback.waveFrontSet_mapPushforward_subset_covectorPushforward`: the bound
  by a fixed cone.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold and for vector bundles).
-/

public section

open Bundle Set Function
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

namespace TauCeti.BundleTest

/-- **Smooth bundle maps do not enlarge wave front sets**: `WF(T ∘ ϕ) ⊆ WF(T)` for the transpose
`TauCeti.BundleTest.mapDualCLM` of a smooth bundle map `ϕ`. -/
theorem waveFrontSet_mapDualCLM_subset {V : X → Type*} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {ϕ : ∀ x, V x →ₗ[ℝ] U x}
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
    (T : BundleTest I G U →L_c[ℝ] 𝕜) :
    waveFrontSet I (mapDualCLM ϕ hϕ T) ⊆ waveFrontSet I T := by
  rw [mapDualCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset hϕ T

namespace Pullback

variable [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {f : C^∞⟮I, X; J, Y⟯} {ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →ₗ[ℝ] U x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F ((ContinuousMap.ofClass f) *ᵖ V) ↦
      (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G U)))
  {T : BundleTest I G U →L_c[ℝ] 𝕜}

/-- **Hörmander's wave front bound for a pushforward through a bundle morphism.** If `f` is proper
on the support of a functional `T` on the tests of `U`, every covector `(y, η)` in the wave front
set of the pushforward `f_*^ϕ T` lies over a point `x ∈ supp T` with `f x = y`, at which either
`η ∘ D f(x) = 0` or `(x, η ∘ D f(x))` lies in the wave front set of `T`. -/
theorem waveFrontSet_mapPushforward_subset (hT : IsProperOnSupport ⇑T f) :
    waveFrontSet J (mapPushforward ϕ hϕ T hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧ (p.snd ∘L mfderiv I J f x = 0 ∨
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T)} := by
  rw [mapPushforward_eq_pushforward]
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_pushforward_subset _ hp
  exact ⟨x, dsupport_mapDualCLM_subset ϕ hϕ T hx, hxp,
    h.imp_right fun h ↦ waveFrontSet_mapDualCLM_subset hϕ T h⟩

/-- **Pushforward through a bundle morphism along a submersion.** If `f` is proper on the support of
`T` and its differential is surjective at every point of the support of `T`, every covector `(y, η)`
in the wave front set of `f_*^ϕ T` lies over a point `x ∈ supp T` with `f x = y` and
`(x, η ∘ D f(x))` in the wave front set of `T`. -/
theorem waveFrontSet_mapPushforward_subset_of_surjective (hT : IsProperOnSupport ⇑T f)
    (hf : ∀ x ∈ dsupport T, Surjective (mfderiv I J f x)) :
    waveFrontSet J (mapPushforward ϕ hϕ T hT) ⊆
      {p | ∃ x ∈ dsupport T, f x = p.proj ∧
        TotalSpace.mk x (p.snd ∘L mfderiv I J f x) ∈ waveFrontSet I T} := by
  rw [mapPushforward_eq_pushforward]
  intro p hp
  obtain ⟨x, hx, hxp, h⟩ := waveFrontSet_pushforward_subset_of_surjective _
    (fun x hx ↦ hf x (dsupport_mapDualCLM_subset ϕ hϕ T hx)) hp
  exact ⟨x, dsupport_mapDualCLM_subset ϕ hϕ T hx, hxp, waveFrontSet_mapDualCLM_subset hϕ T h⟩

/-- **Hörmander's bound for a pushforward through a bundle morphism, with a fixed cone.** If `T` is
supported in `C` and its wave front set lies in `Γ`, the wave front set of `f_*^ϕ T` lies in the
cone `f_* (Γ, C)` (`ContMDiffMap.covectorPushforward`), which depends neither on `T` nor on `ϕ`. -/
theorem waveFrontSet_mapPushforward_subset_covectorPushforward (hT : IsProperOnSupport ⇑T f)
    {C : Set X} (hTC : dsupport T ⊆ C) {Γ : Set (CotangentBundle I X)}
    (hTΓ : waveFrontSet I T ⊆ Γ) :
    waveFrontSet J (mapPushforward ϕ hϕ T hT) ⊆ f.covectorPushforward C Γ := by
  rw [mapPushforward_eq_pushforward]
  exact waveFrontSet_pushforward_subset_covectorPushforward _
    ((dsupport_mapDualCLM_subset ϕ hϕ T).trans hTC)
    ((waveFrontSet_mapDualCLM_subset hϕ T).trans hTΓ)

end Pullback

end TauCeti.BundleTest
