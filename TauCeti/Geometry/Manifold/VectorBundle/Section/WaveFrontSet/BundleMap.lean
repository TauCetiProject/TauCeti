/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM.PrecompSMul
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport

/-!
# Smooth bundle maps do not enlarge wave front sets

Let `ϕ x : V₁ x → V₂ x` be a smooth family of fibrewise linear maps between smooth real vector
bundles over a manifold without boundary modelled on a finite-dimensional real inner product space,
acting on bundle tests (`TauCeti.BundleTest.mapCLM`) as the local operator
`ContMDiffSection.mapLinearMap`. For a real- or complex-valued functional `T` on the bundle tests of
`V₂`, its transpose `T ∘ ϕ` (`TauCeti.BundleTest.localOperatorDualCLM`) on the tests of `V₁`
satisfies every invariant notion of microlocal regularity wherever `T` does
(`TauCeti.BundleTest.IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap`), so its wave front set
lies in that of `T` (`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap_subset`,
`TauCeti.BundleTest.waveFrontSet_precompCompactConvergenceCLM_mapCLM_subset`); in the second form,
with `T ∘ ϕ` written as a composite with `TauCeti.BundleTest.mapCLM`, the manifold need not be
Lindelöf and may have boundary. In particular the contraction `φ ↦ T (φ s)` of `T` with a smooth
section `s` of `V₂` (`TauCeti.BundleTest.smulSectionDualCLM`) has wave front set in that of `T`
(`TauCeti.BundleTest.waveFrontSet_smulSectionDualCLM_subset`). This extends
`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`, for differential operators on
manifolds modelled by `𝓘(ℝ, E)`, to bundle maps on any boundaryless model. In particular a smooth
section `A` of the hom bundle `Hom(V, W)` acting on distributional sections
(`TauCeti.BundleDistribution.mapCLM`) does not enlarge wave front sets: `WF(A T) ⊆ WF(T)`
(`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`). This is the smooth multiplication of
Hörmander I, §8.1, for bundle maps; multiplication by smooth functions is
`TauCeti.BundleTest.waveFrontSet_smulLeftDualCLM_subset`. The same holds for the `H^s` wave front
set and the singular support
(`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset`,
`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap_subset`,
`TauCeti.BundleDistribution.sobolevWaveFrontSet_mapCLM_subset`,
`TauCeti.BundleDistribution.singularSupport_mapCLM_subset`). If `A` has a smooth fibrewise left
inverse, all three are preserved (`TauCeti.BundleDistribution.waveFrontSet_mapCLM`,
`TauCeti.BundleDistribution.sobolevWaveFrontSet_mapCLM`,
`TauCeti.BundleDistribution.singularSupport_mapCLM`).

If `ϕ` has a smooth fibrewise right inverse `ψ`, for instance if `ϕ` is a smooth bundle
isomorphism, then `T = (T ∘ ϕ) ∘ ψ`, so the transpose changes no invariant notion of microlocal
regularity (`TauCeti.BundleTest.isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff`), and
`T ∘ ϕ` has the same wave front set, `H^s` wave front set and singular support as `T`
(`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap`,
`TauCeti.BundleTest.waveFrontSet_precompCompactConvergenceCLM_mapCLM`,
`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap`,
`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap`). For a bundle which is
also a vector bundle over a normed field extension `𝕂` of `ℝ`, multiplication by a nonzero
constant `c : 𝕂` is such an isomorphism, so the multiple `s ↦ T (c s)` of `T` has the microlocal
regularity (`TauCeti.BundleTest.isMicrolocallyAt_precompSMulCLM_iff`), wave front set, `H^s` wave
front set and singular support of `T`
(`TauCeti.BundleTest.waveFrontSet_precompSMulCLM`,
`TauCeti.BundleTest.sobolevWaveFrontSet_precompSMulCLM`,
`TauCeti.BundleTest.singularSupport_precompSMulCLM`).

## The argument

In a chart `c` with smooth inverse and frames `t₁` of `V₁`, `t₂` of `V₂` over its source, the bundle
map reads as the smooth family of linear maps `G z = t₂ ∘ ϕ (c⁻¹ z) ∘ t₁⁻¹` of the model fibres on
the chart target. So `ϕ` sends the chart extension of `φ • v` to the chart extension of
`∑ₖ (gₖ φ) • bₖ`, for a basis `(bₖ)` of the model fibre of `V₂` and the coordinates `gₖ` of
`z ↦ G z v` (`Bundle.Trivialization.mapCLM_chartTestCLM`). Near a point of the chart target, with
the `gₖ` extended smoothly, the component of `T ∘ ϕ` along `v` is therefore `∑ₖ gₖ Sₖ` for the
components `Sₖ` of `T` along the `bₖ`
(`TauCeti.BundleTest.exists_chart_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM`,
shared with the local regularity version
`TauCeti.BundleTest.IsLocallyAt.precompCompactConvergenceCLM_mapCLM`), and invariant notions of
microlocal regularity are preserved by smooth multiples and finite sums.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.1 (smooth multiplication does not enlarge wave front sets) and §8.2 (wave
  front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace Distribution
open scoped ContDiff Manifold Topology CompactConvergenceCLM Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

namespace TauCeti.BundleTest

open Bundle.Trivialization

variable {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop} {T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜}
  {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}

omit [I.Boundaryless] [LindelofSpace M] in
/-- For an invariant notion of microlocal regularity `P`, if a functional `T` on the bundle tests of
`V₂` satisfies `P` at a covector, so does `T ∘ ϕ` for a smooth bundle map `ϕ`, acting on tests by
`TauCeti.BundleTest.mapCLM`. -/
theorem IsMicrolocallyAt.precompCompactConvergenceCLM_mapCLM
    (hP : IsInvariantMicrolocalRegularity P) (h : IsMicrolocallyAt P T x ξ) :
    IsMicrolocallyAt P ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) x ξ := by
  obtain ⟨_, _, _, hc₀, hcs₀, _, hx₀, _⟩ := isMicrolocallyAt_def.1 h
  obtain ⟨c, hc, hcs, hct₁, hct₂, hx, hcomp⟩ :=
    exists_chart_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM (𝕜 := 𝕜) ϕ hϕ
      hc₀ hcs₀ hx₀
  have hT := (isMicrolocallyAt_iff hP T hc hcs hct₂ hx ξ).1 h
  refine (isMicrolocallyAt_iff hP _ hc hcs hct₁ hx ξ).2 fun v ↦ ?_
  obtain ⟨B, g, hg, hyB, hBt, hB⟩ := hcomp v
  rw [← hP.restrictCLM_iff hBt hyB, hB T]
  exact hP.sum hyB fun k _ ↦ hP.smulLeftCLM (hg k) ((hP.restrictCLM_iff hBt hyB _).2 (hT _))

include hϕ in
/-- For an invariant notion of microlocal regularity `P`, if a functional `T` on the bundle tests of
`V₂` satisfies `P` at a covector, so does its transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap
    (hP : IsInvariantMicrolocalRegularity P) (h : IsMicrolocallyAt P T x ξ) :
    IsMicrolocallyAt P (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ := by
  rw [← precompCompactConvergenceCLM_mapCLM_eq_localOperatorDualCLM]
  exact h.precompCompactConvergenceCLM_mapCLM hϕ hP

omit [I.Boundaryless] [LindelofSpace M] in
/-- If a functional `T` on the bundle tests of `V₂` is microlocally smooth at a covector, so is
`T ∘ ϕ` for a smooth bundle map `ϕ`, acting on tests by `TauCeti.BundleTest.mapCLM`. -/
theorem IsMicrolocallySmoothAt.precompCompactConvergenceCLM_mapCLM
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) x ξ :=
  isMicrolocallySmoothAt_def.2 <| IsMicrolocallyAt.precompCompactConvergenceCLM_mapCLM hϕ
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt (isMicrolocallySmoothAt_def.1 h)

include hϕ in
/-- If a functional `T` on the bundle tests of `V₂` is microlocally smooth at a covector, so is its
transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ := by
  rw [← precompCompactConvergenceCLM_mapCLM_eq_localOperatorDualCLM]
  exact h.precompCompactConvergenceCLM_mapCLM hϕ

variable (ϕ) in
omit [I.Boundaryless] [LindelofSpace M] in
/-- **Smooth bundle maps do not enlarge wave front sets**, with the bundle map acting on tests by
`TauCeti.BundleTest.mapCLM`: the wave front set of `T ∘ ϕ` lies in that of `T`. -/
theorem waveFrontSet_precompCompactConvergenceCLM_mapCLM_subset
    (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    waveFrontSet I ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) ⊆ waveFrontSet I T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1, fun h ↦
    (mem_waveFrontSet_iff.1 hp).2 (h.precompCompactConvergenceCLM_mapCLM hϕ)⟩

include hϕ in
/-- **Smooth bundle maps do not enlarge wave front sets.** The wave front set of the transpose
`T ∘ ϕ` lies in that of `T`, for a functional `T` on the bundle tests of `V₂` and a smooth bundle
map `ϕ`. -/
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap_subset (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆ waveFrontSet I T := by
  rw [← precompCompactConvergenceCLM_mapCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T

/-- **Contractions do not enlarge wave front sets.** The wave front set of the contraction
`φ ↦ T (φ s)` of a functional `T` on the bundle tests of `V₂` with a smooth section `s` lies in that
of `T`. -/
theorem waveFrontSet_smulSectionDualCLM_subset (s : Cₛ^∞⟮I; F₂, V₂⟯)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    waveFrontSet I (smulSectionDualCLM s T) ⊆ waveFrontSet I T := by
  rw [smulSectionDualCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ T

section

variable [MeasurableSpace E] [BorelSpace E]

include hϕ in
/-- **Smooth bundle maps do not enlarge `H^s` wave front sets.** The `H^s` wave front set of the
transpose `T ∘ ϕ` lies in that of `T`, for a functional `T` on the bundle tests of `V₂` and a smooth
bundle map `ϕ`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I s (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆
        sobolevWaveFrontSet I s T :=
  fun _ hp ↦ mem_sobolevWaveFrontSet_iff.2 ⟨(mem_sobolevWaveFrontSet_iff.1 hp).1, fun h ↦
    (mem_sobolevWaveFrontSet_iff.1 hp).2 (isMicrolocallySobolevAt_def.2 <|
      (isMicrolocallySobolevAt_def.1 h).localOperatorDualCLM_mapLinearMap hϕ
        (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s))⟩

include hϕ in
/-- **Smooth bundle maps do not enlarge singular supports.** The singular support of the transpose
`T ∘ ϕ` lies in that of `T`, for a functional `T` on the bundle tests of `V₂` and a smooth bundle
map `ϕ`. -/
theorem singularSupport_localOperatorDualCLM_mapLinearMap_subset
    (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    singularSupport I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆
        singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_localOperatorDualCLM_mapLinearMap_subset hϕ T)

end

/-! ### Bundle maps with a smooth right inverse -/

section RightInverse

variable {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)

include hψ hϕψ in
/-- **Bundle maps with a smooth right inverse preserve microlocal regularity.** If the smooth
bundle map `ϕ` has a smooth fibrewise right inverse `ψ`, for instance if `ϕ` is a smooth bundle
isomorphism, then for every invariant notion of microlocal regularity `P` the transpose `T ∘ ϕ`
satisfies `P` at a covector exactly when `T` does. -/
theorem isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff
    (hP : IsInvariantMicrolocalRegularity P) :
    IsMicrolocallyAt P (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ ↔
      IsMicrolocallyAt P T x ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.localOperatorDualCLM_mapLinearMap hϕ hP⟩
  simpa [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ] using
    h.localOperatorDualCLM_mapLinearMap hψ hP

include hψ hϕψ in
/-- If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, the transpose `T ∘ ϕ` is
microlocally smooth at a covector exactly when `T` is. -/
theorem isMicrolocallySmoothAt_localOperatorDualCLM_mapLinearMap_iff :
    IsMicrolocallySmoothAt (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ ↔
      IsMicrolocallySmoothAt T x ξ := by
  simp only [isMicrolocallySmoothAt_def]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt

include hψ hϕψ in
/-- **Bundle maps with a smooth right inverse preserve wave front sets.** If the smooth bundle map
`ϕ` has a smooth fibrewise right inverse, for instance if `ϕ` is a smooth bundle isomorphism, the
transpose `T ∘ ϕ` of a functional `T` on the bundle tests of `V₂` has the same wave front set as
`T`. -/
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) = waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff,
    isMicrolocallySmoothAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ]

omit [I.Boundaryless] [LindelofSpace M] in
include hψ hϕψ in
/-- **Bundle maps with a smooth right inverse preserve wave front sets**, with the bundle map acting
on tests by `TauCeti.BundleTest.mapCLM`: if the smooth bundle map `ϕ` has a smooth fibrewise right
inverse, for instance if `ϕ` is a smooth bundle isomorphism, then `T ∘ ϕ` has the same wave front
set as `T`. -/
theorem waveFrontSet_precompCompactConvergenceCLM_mapCLM (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    waveFrontSet I ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) = waveFrontSet I T := by
  -- `T = (T ∘ ϕ) ∘ ψ`, so each wave front set lies in the other.
  have hT : T = (mapCLM ψ hψ).precompCompactConvergenceCLM 𝕜
      ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) := by
    refine DFunLike.ext _ _ fun s ↦ ?_
    rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
      ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
    refine congrArg T (BundleTest.ext fun x ↦ ?_)
    rw [mapCLM_apply, mapCLM_apply, hϕψ]
  exact (waveFrontSet_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ T).antisymm
    ((congrArg (waveFrontSet I) hT).le.trans
      (waveFrontSet_precompCompactConvergenceCLM_mapCLM_subset ψ hψ _))

section

variable [MeasurableSpace E] [BorelSpace E]

include hψ hϕψ in
/-- If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, the transpose `T ∘ ϕ` of a
functional `T` on the bundle tests of `V₂` has the same `H^s` wave front set as `T`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I s (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) =
        sobolevWaveFrontSet I s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ
      (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)]

include hψ hϕψ in
/-- If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, the transpose `T ∘ ϕ` of a
functional `T` on the bundle tests of `V₂` has the same singular support as `T`. -/
theorem singularSupport_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜) :
    singularSupport I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) =
        singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ]

end

end RightInverse

/-! ### Constant multiples -/

section PrecompSMul

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace 𝕂 F]
  [IsScalarTower ℝ 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)] [∀ x, IsScalarTower ℝ 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕂 F V]
  [ContMDiffVectorBundle ∞ F V I]

omit [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] in
/-- The multiple `s ↦ T (c s)` is the transpose of the bundle map `v ↦ c v` applied to `T`. -/
private theorem precompSMulCLM_eq_localOperatorDualCLM (c : 𝕂) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) 𝕜 c T = localOperatorDualCLM
      (ContMDiffSection.mapLinearMap (fun x ↦ DistribSMul.toLinearMap ℝ (V x) c)
        (contMDiff_distribSMul_toLinearMap I F V c)) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _) T := by
  ext s
  rw [CompactConvergenceCLM.precompSMulCLM_apply, localOperatorDualCLM_apply,
    ← mapCLM_eq_localOperatorCLM, mapCLM_distribSMul_toLinearMap]

/-- For an invariant notion of microlocal regularity `P`, a nonzero multiple `s ↦ T (c s)` of a
functional `T` satisfies `P` at a covector exactly when `T` does. -/
theorem isMicrolocallyAt_precompSMulCLM_iff (hP : IsInvariantMicrolocalRegularity P) {c : 𝕂}
    (hc : c ≠ 0) {T : BundleTest I F V →L_c[ℝ] 𝕜} :
    IsMicrolocallyAt P (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) 𝕜 c T) x ξ ↔
      IsMicrolocallyAt P T x ξ := by
  rw [precompSMulCLM_eq_localOperatorDualCLM]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff _
    (ψ := fun x ↦ DistribSMul.toLinearMap ℝ (V x) c⁻¹)
    (contMDiff_distribSMul_toLinearMap I F V c⁻¹) (fun _ v ↦ smul_inv_smul₀ hc v) hP

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the wave front set of `T`. -/
@[simp]
theorem waveFrontSet_precompSMulCLM {c : 𝕂} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    waveFrontSet I (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) 𝕜 c T) =
      waveFrontSet I T := by
  rw [precompSMulCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap _
    (ψ := fun x ↦ DistribSMul.toLinearMap ℝ (V x) c⁻¹)
    (contMDiff_distribSMul_toLinearMap I F V c⁻¹) (fun _ v ↦ smul_inv_smul₀ hc v) T

section

variable [MeasurableSpace E] [BorelSpace E]

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the `H^s` wave front set of `T`. -/
@[simp]
theorem sobolevWaveFrontSet_precompSMulCLM (r : ℝ) {c : 𝕂} (hc : c ≠ 0)
    (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    sobolevWaveFrontSet I r (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) 𝕜 c T) =
      sobolevWaveFrontSet I r T := by
  rw [precompSMulCLM_eq_localOperatorDualCLM]
  exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap _
    (ψ := fun x ↦ DistribSMul.toLinearMap ℝ (V x) c⁻¹)
    (contMDiff_distribSMul_toLinearMap I F V c⁻¹) (fun _ v ↦ smul_inv_smul₀ hc v) r T

/-- A nonzero multiple `s ↦ T (c s)` of a functional `T` has the singular support of `T`. -/
@[simp]
theorem singularSupport_precompSMulCLM {c : 𝕂} (hc : c ≠ 0) (T : BundleTest I F V →L_c[ℝ] 𝕜) :
    singularSupport I (CompactConvergenceCLM.precompSMulCLM (RingHom.id ℝ) 𝕜 c T) =
      singularSupport I T := by
  rw [precompSMulCLM_eq_localOperatorDualCLM]
  exact singularSupport_localOperatorDualCLM_mapLinearMap _
    (ψ := fun x ↦ DistribSMul.toLinearMap ℝ (V x) c⁻¹)
    (contMDiff_distribSMul_toLinearMap I F V c⁻¹) (fun _ v ↦ smul_inv_smul₀ hc v) T

end

end PrecompSMul

end TauCeti.BundleTest

namespace TauCeti.BundleDistribution

open BundleTest

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V₁ x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] G) (E := fun x ↦ V₁ x →L[ℝ] W x) x (A x)))

/-- **Smooth bundle maps do not enlarge wave front sets** of distributional sections: for a smooth
section `A` of the hom bundle `Hom(V₁, W)` and a distributional section `T` of `V₁`,
`WF(A T) ⊆ WF(T)`. -/
theorem waveFrontSet_mapCLM_subset {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (T : BundleDistribution I M F₁ V₁ 𝕜) :
    waveFrontSet I (mapCLM hA T) ⊆ waveFrontSet I T := by
  rw [mapCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ T

section

variable [MeasurableSpace E] [BorelSpace E]

/-- **Smooth bundle maps do not enlarge `H^s` wave front sets** of distributional sections: for a
smooth section `A` of the hom bundle `Hom(V₁, W)` and a distributional section `T` of `V₁`,
`WF_s(A T) ⊆ WF_s(T)`. -/
theorem sobolevWaveFrontSet_mapCLM_subset {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (s : ℝ) (T : BundleDistribution I M F₁ V₁ 𝕜) :
    sobolevWaveFrontSet I s (mapCLM hA T) ⊆ sobolevWaveFrontSet I s T := by
  rw [mapCLM_eq_localOperatorDualCLM]
  exact sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ s T

/-- **Smooth bundle maps do not enlarge singular supports** of distributional sections: the
singular support of `A T` lies in that of `T`, for a smooth section `A` of the hom bundle
`Hom(V₁, W)` and a distributional section `T` of `V₁`. -/
theorem singularSupport_mapCLM_subset {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] (T : BundleDistribution I M F₁ V₁ 𝕜) :
    singularSupport I (mapCLM hA T) ⊆ singularSupport I T := by
  rw [mapCLM_eq_localOperatorDualCLM]
  exact singularSupport_localOperatorDualCLM_mapLinearMap_subset _ T

end

/-! ### Bundle maps with a smooth left inverse -/

section LeftInverse

variable [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]

/-- **Bundle maps with a smooth left inverse preserve wave front sets** of distributional sections:
if the smooth section `A` of `Hom(V₁, W)` has a smooth fibrewise left inverse `B`, for instance if
`A` is a smooth bundle isomorphism or the inclusion of a direct summand, then `WF(A T) = WF(T)`. -/
theorem waveFrontSet_mapCLM
    {B : ∀ x, W x →L[ℝ] V₁ x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₁)) ∞
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] F₁) (E := fun x ↦ W x →L[ℝ] V₁ x) x (B x)))
    (hBA : ∀ x, Function.LeftInverse (B x) (A x))
    {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    (T : BundleDistribution I M F₁ V₁ 𝕜) :
    waveFrontSet I (mapCLM hA T) = waveFrontSet I T :=
  (waveFrontSet_mapCLM_subset hA T).antisymm <| by
    simpa only [mapCLM_mapCLM_of_leftInverse hA hB hBA] using
      waveFrontSet_mapCLM_subset hB (mapCLM hA T)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Bundle maps with a smooth left inverse preserve `H^s` wave front sets** of distributional
sections: `WF_s(A T) = WF_s(T)` if `A` has a smooth fibrewise left inverse. -/
theorem sobolevWaveFrontSet_mapCLM
    {B : ∀ x, W x →L[ℝ] V₁ x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₁)) ∞
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] F₁) (E := fun x ↦ W x →L[ℝ] V₁ x) x (B x)))
    (hBA : ∀ x, Function.LeftInverse (B x) (A x))
    {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    (s : ℝ) (T : BundleDistribution I M F₁ V₁ 𝕜) :
    sobolevWaveFrontSet I s (mapCLM hA T) = sobolevWaveFrontSet I s T :=
  (sobolevWaveFrontSet_mapCLM_subset hA s T).antisymm <| by
    simpa only [mapCLM_mapCLM_of_leftInverse hA hB hBA] using
      sobolevWaveFrontSet_mapCLM_subset hB s (mapCLM hA T)

/-- **Bundle maps with a smooth left inverse preserve singular supports** of distributional
sections: `A T` and `T` have the same singular support if `A` has a smooth fibrewise left
inverse. -/
theorem singularSupport_mapCLM
    {B : ∀ x, W x →L[ℝ] V₁ x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F₁)) ∞
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] F₁) (E := fun x ↦ W x →L[ℝ] V₁ x) x (B x)))
    (hBA : ∀ x, Function.LeftInverse (B x) (A x))
    {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
    (T : BundleDistribution I M F₁ V₁ 𝕜) :
    singularSupport I (mapCLM hA T) = singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet, waveFrontSet_mapCLM hA hB hBA]

end LeftInverse

end TauCeti.BundleDistribution
