/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pullback

/-!
# Functoriality and naturality of the pullback of sections in the normal topologies

Let `f : X → Y` and `g : Y → Z` be smooth maps of manifolds without boundary, modelled on
finite-dimensional real inner product spaces, and let `W → Z` be a smooth real vector bundle of
finite rank. For a closed cone `Γ` of nonzero covectors, none of which is conormal to the map, the
pullback of distributional sections is a continuous linear map between Hörmander's spaces `𝓓'_Γ`
with their normal topologies (`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`).
This file proves, as identities of continuous linear maps, that

* `f^* ∘ g^* = (g ∘ f)^*` on `𝓓'_Γ(Z; W)`, when no covector of `Γ` is conormal to `g` or to `g ∘ f`
  (`TauCeti.BundleDistribution.BundleWaveFrontSpace.inclusionCLM_comp_bundlePullbackCLM_comp`);
* the pullback along the identity is the identity
  (`TauCeti.BundleDistribution.BundleWaveFrontSpace.inclusionCLM_comp_bundlePullbackCLM_id`);
* `f^* ∘ A = (A ∘ f) ∘ f^*` for a smooth bundle map `A : V → V'` over `Y`
  (`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM_comp_mapCLM`).

The identities of distributional sections are `TauCeti.BundleDistribution.bundlePullback_comp`,
`TauCeti.BundleDistribution.bundlePullback_id` and
`TauCeti.BundleDistribution.bundlePullback_mapCLM`. The bundles `f*(g*W)` and `(g ∘ f)*W` have the
same fibres `W (g (f x))`, and `W` and `id*W` the same fibres `W z`, but they are different bundles,
so the identities contain the smooth bundle isomorphisms `Bundle.Pullback.compEquiv` and
`Bundle.Pullback.idEquiv`. Likewise the cones `f^* (g^* Γ)` and `(g ∘ f)^* Γ` are equal
(`ContMDiffMap.covectorPullback_comp`), but not by definition, so the identities contain the
inclusion between the spaces for equal cones. For scalar distributions the first identity is
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.inclusionCLM_comp_pullbackCLM_comp`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles) and Theorem 8.2.4 (the
  pullback, its wave front set and its sequential continuity on `𝓓'_Γ`).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §5 (pullbacks in the normal topology).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.BundleWaveFrontSpace

variable {E' H' Y : Type*}
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The identity -/

section Id

variable {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

/-- **The pullback along the identity in the normal topologies.** Let `Γ` be a closed cone of
nonzero covectors of `Y`. The pullback along the identity of `Y`, as a continuous linear map from
`𝓓'_Γ(Y; V)` to `𝓓'_Γ(Y; id*V)`, is the identification `V y ≃ (id*V) y` of the fibres
(`Bundle.Pullback.idEquiv`). The cone `id^* Γ` is `Γ` by `ContMDiffMap.covectorPullback_id`. -/
theorem inclusionCLM_comp_bundlePullbackCLM_id :
    inclusionCLM (ContMDiffMap.covectorPullback_id (n := ∞) Γ).le ∘L
      bundlePullbackCLM (V := V) (𝕜 := 𝕜) (f := ContMDiffMap.id) hΓ hcone hΓ0
        (ContMDiffMap.comp_mfderiv_ne_zero_of_surjective
          (fun _ ↦ by rw [ContMDiffMap.coe_id, mfderiv_id]; exact Function.surjective_id) hΓ0) =
    mapCLM (V := V) (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
      (Pullback.contMDiff_idEquiv (F := F) (V := V)) := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  simp only [ContinuousLinearMap.comp_apply, toBundleDistribution_inclusionCLM,
    toBundleDistribution_mapCLM, toBundleDistribution_bundlePullbackCLM]
  exact bundlePullback_id

end Id

/-! ### Composition -/

section Comp

variable {E H X E'' H'' Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H'' Z] [T2Space Z] [IsManifold K ∞ Z] [LindelofSpace Z]
  {W : Z → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ z, AddCommGroup (W z)] [∀ z, Module ℝ (W z)] [∀ z, TopologicalSpace (W z)]
  [∀ z, IsTopologicalAddGroup (W z)] [∀ z, ContinuousSMul ℝ (W z)]
  [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W K]
  {Γ : Set (CotangentBundle K Z)}
  (hΓ : IsOpen (zeroSectionCompl (E'' →L[ℝ] ℝ) (fun z : Z ↦ TangentSpace K z →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

/-- **Functoriality of the pullback of distributional sections in the normal topologies.** Let `Γ`
be a closed cone of nonzero covectors of `Z`, none of which is conormal to `g : Y → Z` or to `g ∘ f`
for `f : X → Y`. Then `f^* ∘ g^* = (g ∘ f)^*` as continuous linear maps from `𝓓'_Γ(Z; W)` to
`𝓓'_{(g ∘ f)^* Γ}(X; (g ∘ f)*W)`. The left side is defined because the cone `g^* Γ` is closed in the
complement of the zero section (`ContMDiffMap.isOpen_diff_covectorPullback`) and contains no
covector conormal to `f` (`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`). It takes values in
`𝓓'_{f^* (g^* Γ)}(X; f*(g*W))`, which is carried to the target by the identification of the fibres
`Bundle.Pullback.compEquiv` and the equality of cones `ContMDiffMap.covectorPullback_comp`. -/
theorem inclusionCLM_comp_bundlePullbackCLM_comp (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    inclusionCLM (ContMDiffMap.covectorPullback_comp (by simp) g f Γ).ge ∘L
      mapCLM (V := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W))
        (W := (ContinuousMap.ofClass (g.comp f)) *ᵖ W)
        (Pullback.contMDiff_compEquiv (F := F) (W := W) g f) ∘L
      bundlePullbackCLM (V := (ContinuousMap.ofClass g) *ᵖ W) (𝕜 := 𝕜) (f := f)
        (ContMDiffMap.isOpen_diff_covectorPullback (by simp) hΓ hcone hg)
        (fun _ hp t ht ↦ ContMDiffMap.smul_mem_covectorPullback (fun q hq ↦ hcone q hq t ht) hp)
        (fun _ hp ↦ ContMDiffMap.ne_zero_of_mem_covectorPullback hg hp)
        (ContMDiffMap.comp_mfderiv_ne_zero_of_comp (by simp) g f hgf) ∘L
      bundlePullbackCLM (V := W) hΓ hcone hΓ0 hg =
    bundlePullbackCLM (V := W) hΓ hcone hΓ0 hgf := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  simp only [ContinuousLinearMap.comp_apply, toBundleDistribution_inclusionCLM,
    toBundleDistribution_mapCLM, toBundleDistribution_bundlePullbackCLM]
  exact (bundlePullback_comp f g _ _).symm

end Comp

/-! ### Bundle maps -/

section BundleMap

variable {E H X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : Y → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)] [∀ y, TopologicalSpace (V' y)]
  [∀ y, IsTopologicalAddGroup (V' y)] [∀ y, ContinuousSMul ℝ (V' y)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' J]
  {f : C^∞⟮I, X; J, Y⟯} {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

/-- **Naturality of the pullback in the normal topologies.** For a smooth section `A` of the Hom
bundle `Hom(V, V')` over `Y`, `f^* ∘ A = (A ∘ f) ∘ f^*` as continuous linear maps from `𝓓'_Γ(Y; V)`
to `𝓓'_{f^* Γ}(X; f*V')`, where `A ∘ f : x ↦ A (f x)` is the pulled-back bundle map from `f*V` to
`f*V'` (`Bundle.Pullback.contMDiff_hom_comp`). -/
theorem bundlePullbackCLM_comp_mapCLM {A : ∀ y, V y →L[ℝ] V' y}
    (hA : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F')) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F') (E := fun y ↦ V y →L[ℝ] V' y) y (A y))) :
    bundlePullbackCLM (𝕜 := 𝕜) hΓ hcone hΓ0 hN ∘L mapCLM hA =
      mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := (ContinuousMap.ofClass f) *ᵖ V')
        (Pullback.contMDiff_hom_comp f hA) ∘L bundlePullbackCLM (𝕜 := 𝕜) hΓ hcone hΓ0 hN := by
  refine ContinuousLinearMap.ext fun u ↦ ext ?_
  simp only [ContinuousLinearMap.comp_apply, toBundleDistribution_mapCLM,
    toBundleDistribution_bundlePullbackCLM]
  refine (bundlePullback_mapCLM f hA fun p hp ↦
    hN p (u.waveFrontSet_toBundleDistribution_subset hp)).trans ?_
  refine Eq.trans ?_ (toBundleDistribution_mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V)
    (W := (ContinuousMap.ofClass f) *ᵖ V') _ _).symm
  rw [toBundleDistribution_bundlePullbackCLM]

end BundleMap

end TauCeti.BundleDistribution.BundleWaveFrontSpace
