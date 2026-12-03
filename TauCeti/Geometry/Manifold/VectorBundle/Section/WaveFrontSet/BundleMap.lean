/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# Smooth bundle maps do not enlarge wave front sets

Let `ϕ x : V₁ x → V₂ x` be a smooth family of fibrewise linear maps between smooth real vector
bundles over a manifold without boundary modelled on a finite-dimensional real inner product
space, acting on bundle tests (`TauCeti.BundleTest.mapCLM`) as the local operator
`ContMDiffSection.mapLinearMap`. For a real functional `T` on the bundle tests of `V₂`, its
transpose `T ∘ ϕ` (`TauCeti.BundleTest.localOperatorDualCLM`) on the tests of `V₁` satisfies every
invariant notion of microlocal regularity wherever `T` does
(`TauCeti.BundleTest.IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap`), so its wave front set
lies in that of `T` (`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap_subset`).
This extends `TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`, for differential
operators on manifolds modelled by `𝓘(ℝ, E)`, to bundle maps on any boundaryless model.
In particular a smooth section `A` of
the hom bundle `Hom(V, W)` acting on distributional sections
(`TauCeti.BundleDistribution.mapCLM`) does not enlarge wave front sets:
`WF(A T) ⊆ WF(T)` (`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`). This is the smooth
multiplication of Hörmander I, §8.1, for bundle maps; multiplication by smooth functions is
`TauCeti.BundleTest.waveFrontSet_smulLeftDualCLM_subset`. The same holds for the `H^s` wave front
set and the singular support
(`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset`,
`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap_subset`). Likewise `T ∘ ϕ`
satisfies every invariant notion of local regularity near the points where `T` does
(`TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`), such as being `H^{s,p}`
near a point.

If `ϕ` has a smooth fibrewise right inverse `ψ`, for instance if `ϕ` is a smooth bundle
isomorphism, then `T = (T ∘ ϕ) ∘ ψ`, so the transpose changes no invariant notion of microlocal
or local regularity (`TauCeti.BundleTest.isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff`,
`TauCeti.BundleTest.isLocallyAt_localOperatorDualCLM_mapLinearMap_iff`), and
`T ∘ ϕ` has the same wave front set, `H^s` wave front set and singular support as `T`
(`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap`,
`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap`,
`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap`).

## The argument

In a chart `c` with smooth inverse and frames `t₁` of `V₁`, `t₂` of `V₂` over its source, the bundle
map reads as the smooth family of linear maps `G z = t₂ ∘ ϕ (c⁻¹ z) ∘ t₁⁻¹` of the model fibres on
the chart target. So `ϕ` sends the chart extension of `φ • v` to the chart extension of
`∑ₖ (gₖ φ) • bₖ`, for a basis `(bₖ)` of the model fibre of `V₂` and the coordinates `gₖ` of
`z ↦ G z v` (`Bundle.Trivialization.mapCLM_chartTestCLM`). Near a point of the chart target, with
the `gₖ` extended smoothly, the component of `T ∘ ϕ` along `v` is therefore `∑ₖ gₖ Sₖ` for the
components `Sₖ` of `T` along the `bₖ`, and invariant notions of microlocal regularity are
preserved by smooth multiples and finite sums.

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

namespace Bundle.Trivialization

open TauCeti TauCeti.BundleTest

variable (t₁ : Trivialization F₁ (π F₁ V₁)) [MemTrivializationAtlas t₁]
  (t₂ : Trivialization F₂ (π F₂ V₂)) [MemTrivializationAtlas t₂]
  {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
  (hct₁ : c.source ⊆ t₁.baseSet) (hct₂ : c.source ⊆ t₂.baseSet)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [LindelofSpace M]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
include hϕ hcs hct₁ hct₂ in
/-- **A bundle map read in a chart and two frames.** For a vector `v` of the model fibre of `V₁`,
the image under `ϕ` of `t₁⁻¹ v`, read in the frame `t₂` and along the inverse chart, is a smooth
function on the chart target. -/
private theorem contDiffOn_trivialization_bundleMap_symm (v : F₁) :
    ContDiffOn ℝ ∞ (fun z ↦ (t₂ ⟨c.symm z, ϕ (c.symm z) (t₁.symm (c.symm z) v)⟩).2) c.target := by
  rw [← contMDiffOn_iff_contDiffOn]
  -- The point `t₁⁻¹ (c⁻¹ z, v)` of the total space of `V₁` depends smoothly on `z`.
  have h₁ : ContMDiffOn 𝓘(ℝ, E) (I.prod 𝓘(ℝ, F₁)) ∞
      (fun z ↦ t₁.toOpenPartialHomeomorph.symm (c.symm z, v)) c.target :=
    t₁.contMDiffOn_symm.comp (hcs.prodMk contMDiffOn_const) fun z hz ↦
      t₁.mem_target.2 (hct₁ (c.map_target hz))
  have h₂ := t₂.contMDiffOn.comp (hϕ.comp_contMDiffOn h₁) fun z hz ↦ ?_
  · refine (contMDiff_snd.comp_contMDiffOn h₂).congr fun z hz ↦ ?_
    have hz₁ : c.symm z ∈ t₁.baseSet := hct₁ (c.map_target hz)
    have hp : t₁.toOpenPartialHomeomorph.symm (c.symm z, v) = ⟨c.symm z, t₁.symm (c.symm z) v⟩ :=
      t₁.mk_symm hz₁ v |>.symm
    exact (congrArg (fun q : TotalSpace F₁ V₁ ↦ (t₂ ⟨q.proj, ϕ q.proj q.snd⟩).2) hp).symm
  · simp only [mem_preimage, Function.comp_apply, t₂.mem_source]
    rw [t₁.proj_symm_apply (t₁.mem_target.2 (hct₁ (c.map_target hz)))]
    exact hct₂ (c.map_target hz)

omit [FiniteDimensional ℝ F₂] in
include hct₂ in
/-- **A bundle map on chart extensions of test functions.** The bundle map `ϕ` sends the chart
extension through the frame `t₁` of a test function `φ • v` to the sum of the chart extensions
through the frame `t₂` of the test functions `ψₖ • bₖ`, whenever `ψₖ` is `φ` times the `k`-th
coordinate in the basis `b` of `ϕ (t₁⁻¹ v)` read in `t₂`. -/
theorem mapCLM_chartTestCLM {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F₂) (v : F₁)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (ψ : ι → 𝓓(⟨c.target, c.open_target⟩, ℝ))
    (hψ : ∀ k z, ψ k z =
      b.repr ((t₂ ⟨c.symm z, ϕ (c.symm z) (t₁.symm (c.symm z) v)⟩).2) k * φ z) :
    mapCLM ϕ hϕ (t₁.chartTestCLM c hc hct₁ (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ v) φ)) =
      ∑ k, t₂.chartTestCLM c hc hct₂ (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ (b k)) (ψ k)) := by
  refine BundleTest.ext fun m ↦ ?_
  rw [BundleTest.mapCLM_apply, BundleTest.sum_apply]
  by_cases hm : m ∈ c.source
  · set w := (t₂ ⟨m, ϕ m (t₁.symm m v)⟩).2
    simp only [chartTestCLM_apply_of_mem _ _ _ _ _ hm, TestFunction.postcompCLM_apply,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, hψ]
    -- The coordinates of `w` reassemble `w`, which `t₂⁻¹` sends back to `ϕ (t₁⁻¹ v)`.
    have hw : ∑ k, (b.repr w k * φ (c m)) • b k = φ (c m) • w := by
      simp_rw [mul_comm _ (φ (c m)), mul_smul, ← Finset.smul_sum, b.sum_repr]
    rw [c.left_inv hm, ← map_sum, hw, map_smul, map_smul, map_smul, symmL_apply, symmL_apply,
      t₂.symm_apply_apply_mk (hct₂ hm)]
    all_goals first | exact hct₁ hm | exact hct₂ hm
  · simp [chartTestCLM_apply_of_notMem _ _ _ _ _ hm]

include hcs in
/-- **The components of `T ∘ ϕ` near a point of a chart.** Near every point `y` of the target of a
smooth chart `c` with smooth inverse and frames `t₁`, `t₂` over its source, there are an open
neighbourhood `B` of `y` in the chart target and smooth functions `gₖ` on the model space such
that over `B`, for every functional `T` on the bundle tests of `V₂`, the component along `v` of
`T ∘ ϕ` is `∑ₖ gₖ Sₖ`, for the components `Sₖ` of `T` along the vectors of the basis
`Module.finBasis ℝ F₂`. -/
private theorem exists_restrictCLM_chartComponent_localOperatorDualCLM_mapLinearMap {y : E}
    (hy : y ∈ c.target) (v : F₁) :
    ∃ (B : Opens E) (g : Fin (Module.finrank ℝ F₂) → E → ℝ) (hg : ∀ k, ContDiff ℝ ∞ (g k)),
      y ∈ B ∧ B ≤ ⟨c.target, c.open_target⟩ ∧ ∀ T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ,
        (restrictCLM (t₁.chartComponent c hc hct₁
            (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
              ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) v) :
          𝓓'(B, ℂ)) =
          ∑ k, Distribution.smulLeftCLM (hg k)
            (restrictCLM (t₂.chartComponent c hc hct₂ T (Module.finBasis ℝ F₂ k))) := by
  set b := Module.finBasis ℝ F₂
  set G : E → F₂ := fun z ↦ (t₂ ⟨c.symm z, ϕ (c.symm z) (t₁.symm (c.symm z) v)⟩).2
  -- Extend the coordinates of `G` from a neighbourhood of `y` with compact closure in the chart
  -- target.
  obtain ⟨B, hBo, hyB, hBs, hBc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    c.open_target (singleton_subset_iff.2 hy)
  have hG := contDiffOn_trivialization_bundleMap_symm (hϕ := hϕ) t₁ t₂ (hcs := hcs) (hct₁ := hct₁)
    (hct₂ := hct₂) v
  have hGk (k : Fin (Module.finrank ℝ F₂)) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ b.repr (G z) k) c.target :=
    (b.coord k).toContinuousLinearMap.contDiff.comp_contDiffOn hG
  choose g hg _ _ _ hgf using fun k ↦
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (hGk k) hBc c.open_target hBs
  have hgB (k) : EqOn (g k) (fun z ↦ b.repr (G z) k) B := fun z hz ↦
    (hgf k z (subset_closure hz)).eq_of_nhds
  have hBt : (⟨B, hBo⟩ : Opens E) ≤ ⟨c.target, c.open_target⟩ := fun z hz ↦ hBs (subset_closure hz)
  refine ⟨⟨B, hBo⟩, g, hg, singleton_subset_iff.1 hyB, hBt, fun T ↦ ?_⟩
  ext φ
  simp only [restrictCLM_apply, chartComponent_apply, Distribution.smulLeftCLM_apply,
    _root_.sum_apply, localOperatorDualCLM_apply]
  rw [← Complex.ofReal_sum, ← map_sum, ← mapCLM_eq_localOperatorCLM]
  congr 2
  refine mapCLM_chartTestCLM (hϕ := hϕ) t₁ t₂ (hc := hc) (hct₁ := hct₁) (hct₂ := hct₂) b v _ _
    fun k z ↦ ?_
  simp only [TestFunction.coe_monoCLM_of_le le_rfl hBt, TestFunction.smulLeftCLM_apply,
    smul_eq_mul]
  by_cases hz : φ z = 0
  · simp [hz]
  · rw [hgB k (φ.tsupport_subset (subset_tsupport _ hz))]

end Bundle.Trivialization

namespace TauCeti.BundleTest

open Bundle.Trivialization

variable {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop} {T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ}
  {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}

include hϕ in
/-- For an invariant notion of microlocal regularity `P`, if a functional `T` on the bundle tests of
`V₂` satisfies `P` at a covector, so does its transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap
    (hP : IsInvariantMicrolocalRegularity P) (h : IsMicrolocallyAt P T x ξ) :
    IsMicrolocallyAt P (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ := by
  set t₁ := trivializationAt F₁ V₁ x
  set t₂ := trivializationAt F₂ V₂ x
  obtain ⟨c, hc, hcs, hct, hx⟩ := exists_chart_source_subset (I := I) (n := ∞)
    (t₁.open_baseSet.inter t₂.open_baseSet)
    ⟨mem_baseSet_trivializationAt F₁ V₁ x, mem_baseSet_trivializationAt F₂ V₂ x⟩
  have hct₁ : c.source ⊆ t₁.baseSet := fun _ h ↦ (hct h).1
  have hct₂ : c.source ⊆ t₂.baseSet := fun _ h ↦ (hct h).2
  have hT := (isMicrolocallyAt_iff hP T hc hcs hct₂ hx ξ).1 h
  refine (isMicrolocallyAt_iff hP _ hc hcs hct₁ hx ξ).2 fun v ↦ ?_
  obtain ⟨B, g, hg, hyB, hBt, hB⟩ :=
    exists_restrictCLM_chartComponent_localOperatorDualCLM_mapLinearMap (hϕ := hϕ) t₁ t₂
      (hc := hc) (hcs := hcs) (hct₁ := hct₁) (hct₂ := hct₂) (c.map_source hx) v
  rw [← hP.restrictCLM_iff hBt hyB, hB T]
  exact hP.sum hyB fun k _ ↦ hP.smulLeftCLM (hg k) ((hP.restrictCLM_iff hBt hyB _).2 (hT _))

include hϕ in
/-- For an invariant notion of local regularity `Q`, if a functional `T` on the bundle tests of `V₂`
satisfies `Q` near a point, so does its transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsLocallyAt.localOperatorDualCLM_mapLinearMap
    {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hQ : IsInvariantLocalRegularity Q)
    (h : IsLocallyAt Q T x) :
    IsLocallyAt Q (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x := by
  set t₁ := trivializationAt F₁ V₁ x
  set t₂ := trivializationAt F₂ V₂ x
  obtain ⟨c, hc, hcs, hct, hx⟩ := exists_chart_source_subset (I := I) (n := ∞)
    (t₁.open_baseSet.inter t₂.open_baseSet)
    ⟨mem_baseSet_trivializationAt F₁ V₁ x, mem_baseSet_trivializationAt F₂ V₂ x⟩
  have hct₁ : c.source ⊆ t₁.baseSet := fun _ h ↦ (hct h).1
  have hct₂ : c.source ⊆ t₂.baseSet := fun _ h ↦ (hct h).2
  have hT := (isLocallyAt_iff hQ T hc hcs hct₂ hx).1 h
  refine (isLocallyAt_iff hQ _ hc hcs hct₁ hx).2 fun v ↦ ?_
  obtain ⟨B, g, hg, hyB, hBt, hB⟩ :=
    exists_restrictCLM_chartComponent_localOperatorDualCLM_mapLinearMap (hϕ := hϕ) t₁ t₂
      (hc := hc) (hcs := hcs) (hct₁ := hct₁) (hct₂ := hct₂) (c.map_source hx) v
  rw [← hQ.restrictCLM_iff hBt hyB, hB T]
  exact hQ.toIsLocalRegularity.sum hyB fun k _ ↦
    hQ.smulLeftCLM (hg k) ((hQ.restrictCLM_iff hBt hyB).2 (hT _))

include hϕ in
/-- If a functional `T` on the bundle tests of `V₂` is microlocally smooth at a covector, so is its
transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ :=
  isMicrolocallySmoothAt_def.2 <| IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap hϕ
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt (isMicrolocallySmoothAt_def.1 h)

include hϕ in
/-- **Smooth bundle maps do not enlarge wave front sets.** The wave front set of the transpose
`T ∘ ϕ` lies in that of `T`, for a functional `T` on the bundle tests of `V₂` and a smooth bundle
map `ϕ`. -/
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap_subset (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆ waveFrontSet I T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1, fun h ↦
    (mem_waveFrontSet_iff.1 hp).2 (h.localOperatorDualCLM_mapLinearMap hϕ)⟩

section

variable [MeasurableSpace E] [BorelSpace E]

include hϕ in
/-- **Smooth bundle maps do not enlarge `H^s` wave front sets.** The `H^s` wave front set of the
transpose `T ∘ ϕ` lies in that of `T`, for a functional `T` on the bundle tests of `V₂` and a smooth
bundle map `ϕ`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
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
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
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

include hϕψ in
/-- If `ψ` is a fibrewise right inverse of `ϕ`, then transposing a functional by `ϕ` and then by
`ψ` gives it back: `(T ∘ ϕ) ∘ ψ = T`. -/
theorem localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    localOperatorDualCLM (ContMDiffSection.mapLinearMap ψ hψ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ψ hψ)
      (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) = T := by
  ext s
  simp only [localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
  exact congrArg T (BundleTest.ext fun x ↦ by simp [hϕψ])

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
/-- **Bundle maps with a smooth right inverse preserve local regularity.** If the smooth bundle
map `ϕ` has a smooth fibrewise right inverse `ψ`, for instance if `ϕ` is a smooth bundle
isomorphism, then for every invariant notion of local regularity `Q` the transpose `T ∘ ϕ`
satisfies `Q` near a point exactly when `T` does. -/
theorem isLocallyAt_localOperatorDualCLM_mapLinearMap_iff
    {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hQ : IsInvariantLocalRegularity Q) :
    IsLocallyAt Q (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ↔
      IsLocallyAt Q T x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.localOperatorDualCLM_mapLinearMap hϕ hQ⟩
  simpa [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ] using
    h.localOperatorDualCLM_mapLinearMap hψ hQ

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
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) = waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff,
    isMicrolocallySmoothAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ]

section

variable [MeasurableSpace E] [BorelSpace E]

include hψ hϕψ in
/-- If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, the transpose `T ∘ ϕ` of a
functional `T` on the bundle tests of `V₂` has the same `H^s` wave front set as `T`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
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
theorem singularSupport_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    singularSupport I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) =
        singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ]

end

end RightInverse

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
theorem waveFrontSet_mapCLM_subset (T : BundleDistribution I M F₁ V₁) :
    waveFrontSet I (mapCLM hA T) ⊆ waveFrontSet I T := by
  rw [mapCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ T

end TauCeti.BundleDistribution
