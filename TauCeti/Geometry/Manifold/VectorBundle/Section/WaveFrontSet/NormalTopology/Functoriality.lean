/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Pullback.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.ProperPushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward.Closed

/-!
# Functoriality of pullback and pushforward in the normal topologies

Let `f : X → Y` and `g : Y → Z` be smooth maps of manifolds without boundary, modelled on
finite-dimensional real inner product spaces. Pullback and pushforward are continuous linear maps
between the spaces `𝓓'_Γ` of distributions, or distribution densities, with wave front set in a
fixed closed cone `Γ` of nonzero covectors, for the normal topologies
(`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`,
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`). This file proves that they compose:

* `TauCeti.BundleTest.DensityWaveFrontSpace.inclusionCLM_comp_pushforwardCLM_comp`:
  `g_* ∘ f_* = (g ∘ f)_*` on `{u ∈ 𝓓'_Γ(X) | supp u ⊆ C}`, when `f` and `g ∘ f` are proper on `C`;
* `TauCeti.BundleDistribution.ScalarWaveFrontSpace.inclusionCLM_comp_pullbackCLM_comp`:
  `f^* ∘ g^* = (g ∘ f)^*` on `𝓓'_Γ(Z)`, when no covector of `Γ` is conormal to `g` or to `g ∘ f`.

The identities of distributions are `TauCeti.BundleTest.pushforward_pushforward` and
`TauCeti.BundleDistribution.pullback_comp`. What is needed to state them for the operators on
`𝓓'_Γ` is that the target cone of the first operator is a legitimate source cone for the second: a
cone of nonzero covectors, closed in the complement of the zero section. Closedness is
`ContMDiffMap.isOpen_diff_covectorPushforward` and `ContMDiffMap.isOpen_diff_covectorPullback`. The
cones obtained in two steps and in one step are equal (`ContMDiffMap.covectorPushforward_comp`,
`ContMDiffMap.covectorPullback_comp`), but not by definition, so the identities contain the
inclusion `TauCeti.BundleTest.ChartWaveFrontSpace.inclusionCLM` between the spaces for equal cones.

The pushforward along `g` is defined on the distribution densities supported in `f(C)`, so the
pushforward along `f` enters as a map into that subspace,
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardSupportedInCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorems 8.2.4 and 8.2.13.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §5 and §6.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Distributions

variable {E H X E' H' Y E'' H'' Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H'' Z] [T2Space Z] [IsManifold K ∞ Z]

/-! ### Pushforwards -/

namespace TauCeti.BundleTest.DensityWaveFrontSpace

open BundleDistribution ChartWaveFrontSpace

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ : Set (CotangentBundle I X)} {C : Set X}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

/-- **The pushforward, with the support of its values.** The pushforward
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM` along a map `f` proper on `C`, as a
continuous linear map from the members of `𝓓'_Γ(X)` supported in `C` to the members of
`𝓓'_{f_* (Γ, C)}(Y)` supported in `f(C)`. In this form it can be followed by the pushforward along a
map proper on `f(C)`. -/
def pushforwardSupportedInCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C) :
    supportedIn (densityChartReadings I 𝕜) Γ C →L[𝕜]
      supportedIn (densityChartReadings J 𝕜) (f.covectorPushforward C Γ) (f '' C) :=
  (pushforwardCLM hΓ hcone hΓ0 f hC hΓC).codRestrict _ fun u ↦ mem_supportedIn.2 <| by
    rw [toFunctional_pushforwardCLM]
    exact (dsupport_pushforward_subset _).trans (image_mono (mem_supportedIn.1 u.property))

/-- The underlying element of `𝓓'_{f_* (Γ, C)}(Y)` is the pushforward
`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM`. -/
@[simp]
theorem coe_pushforwardSupportedInCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (u : supportedIn (densityChartReadings I 𝕜) Γ C) :
    (pushforwardSupportedInCLM hΓ hcone hΓ0 f hC hΓC u : DensityWaveFrontSpace 𝕜 _) =
      pushforwardCLM hΓ hcone hΓ0 f hC hΓC u :=
  (rfl)

/-- **Functoriality of the pushforward in the normal topologies.** Let `f : X → Y` and `g : Y → Z`,
and let `f` and `g ∘ f` be proper on `C`, so that `g` is proper on `f(C)`. Then
`g_* ∘ f_* = (g ∘ f)_*` as continuous linear maps from the members of `𝓓'_Γ(X)` supported in `C` to
`𝓓'_{(g ∘ f)_* (Γ, C)}(Z)`. The left side is defined because the cone `f_* (Γ, C)` is closed in the
complement of the zero section (`ContMDiffMap.isOpen_diff_covectorPushforward`); it takes values in
`𝓓'_{g_* (f_* (Γ, C), f(C))}(Z)`, which is the same space by
`ContMDiffMap.covectorPushforward_comp`. -/
theorem inclusionCLM_comp_pushforwardCLM_comp (g : C^∞⟮J, Y; K, Z⟯)
    (f : C^∞⟮I, X; J, Y⟯) (hC : ∀ L : Set Y, IsCompact L → IsCompact (C ∩ f ⁻¹' L))
    (hgfC : ∀ L : Set Z, IsCompact L → IsCompact (C ∩ g.comp f ⁻¹' L))
    (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (hfC : ∀ L : Set Z, IsCompact L → IsCompact (f '' C ∩ g ⁻¹' L) := fun L hL ↦ by
      rw [← image_inter_preimage]
      exact (hgfC L hL).image f.contMDiff.continuous) :
    inclusionCLM (g.covectorPushforward_comp f C Γ).ge ∘L
      pushforwardCLM (𝕜 := 𝕜) (ContMDiffMap.isOpen_diff_covectorPushforward hΓ hC)
        (fun _ hp _ ht ↦ ContMDiffMap.smul_mem_covectorPushforward hcone hp ht)
        (fun _ hp ↦ ContMDiffMap.ne_zero_of_mem_covectorPushforward hΓ0 hp) g hfC
        (fun _ hp ↦ ContMDiffMap.proj_mem_image_of_mem_covectorPushforward hp) ∘L
      pushforwardSupportedInCLM hΓ hcone hΓ0 f hC hΓC =
    pushforwardCLM hΓ hcone hΓ0 (g.comp f) hgfC hΓC := by
  ext1 u
  refine ChartWaveFrontSpace.ext ?_
  simpa using pushforward_pushforward _ _

end TauCeti.BundleTest.DensityWaveFrontSpace

/-! ### Pullbacks -/

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace E''] [BorelSpace E'']
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Γ : Set (CotangentBundle K Z)}
  (hΓ : IsOpen (zeroSectionCompl (E'' →L[ℝ] ℝ) (fun z : Z ↦ TangentSpace K z →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

/-- **Functoriality of the pullback in the normal topologies.** Let `Γ` be a closed cone of nonzero
covectors of `Z`, none of which is conormal to `g : Y → Z` or to `g ∘ f` for `f : X → Y`. Then
`f^* ∘ g^* = (g ∘ f)^*` as continuous linear maps from `𝓓'_Γ(Z)` to `𝓓'_{(g ∘ f)^* Γ}(X)`. The left
side is defined because the cone `g^* Γ` is closed in the complement of the zero section
(`ContMDiffMap.isOpen_diff_covectorPullback`) and contains no covector conormal to `f`
(`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`); it takes values in `𝓓'_{f^* (g^* Γ)}(X)`, which is
the same space by `ContMDiffMap.covectorPullback_comp`. -/
theorem inclusionCLM_comp_pullbackCLM_comp (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    BundleTest.ChartWaveFrontSpace.inclusionCLM
        (ContMDiffMap.covectorPullback_comp (by simp) g f Γ).ge ∘L
      pullbackCLM (𝕜 := 𝕜) (f := f)
        (ContMDiffMap.isOpen_diff_covectorPullback (by simp) hΓ hcone hg)
        (fun _ hp t ht ↦ ContMDiffMap.smul_mem_covectorPullback (fun q hq ↦ hcone q hq t ht) hp)
        (fun _ hp ↦ ContMDiffMap.ne_zero_of_mem_covectorPullback hg hp)
        (ContMDiffMap.comp_mfderiv_ne_zero_of_comp (by simp) g f hgf) ∘L
      pullbackCLM hΓ hcone hΓ0 hg =
    pullbackCLM hΓ hcone hΓ0 hgf := by
  ext1 u
  refine BundleTest.ChartWaveFrontSpace.ext ?_
  simpa using (pullback_comp g f _ _).symm

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
