/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic

/-!
# Smooth bundle maps preserve local regularity

Let `ϕ x : V₁ x → V₂ x` be a smooth family of fibrewise linear maps between smooth real vector
bundles over a manifold without boundary modelled on a finite-dimensional real inner product space,
acting on bundle tests (`TauCeti.BundleTest.mapCLM`) as the local operator
`ContMDiffSection.mapLinearMap`. For a real- or complex-valued functional `T` on the bundle tests of
`V₂`, its transpose `T ∘ ϕ` (`TauCeti.BundleTest.localOperatorDualCLM`) on the tests of `V₁`
satisfies every invariant notion of local regularity near the points where `T` does
(`TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`), such as being `H^{s,p}` near a
point. For `T ∘ ϕ` written as a composite with `TauCeti.BundleTest.mapCLM` this holds on manifolds
that need not be Lindelöf and may have boundary
(`TauCeti.BundleTest.IsLocallyAt.precompCompactConvergenceCLM_mapCLM`).
If `ϕ` has a smooth fibrewise right inverse `ψ`, for instance if `ϕ` is a smooth bundle isomorphism,
then `T = (T ∘ ϕ) ∘ ψ`
(`TauCeti.BundleTest.localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap`), so the
transpose changes no invariant notion of local regularity
(`TauCeti.BundleTest.isLocallyAt_localOperatorDualCLM_mapLinearMap_iff`).
A smooth section `A` of `Hom(V₁, V₂)` acts on distributional sections
(`TauCeti.BundleDistribution.mapCLM`) as the transpose of precomposition of dual-density tests with
`A`, so this action preserves every invariant notion of local regularity
(`TauCeti.BundleTest.IsLocallyAt.mapCLM`).

## The argument

In a chart `c` with smooth inverse and frames `t₁` of `V₁`, `t₂` of `V₂` over its source, the bundle
map reads as the smooth family of linear maps `G z = t₂ ∘ ϕ (c⁻¹ z) ∘ t₁⁻¹` of the model fibres on
the chart target. So `ϕ` sends the chart extension of `φ • v` to the chart extension of
`∑ₖ (gₖ φ) • bₖ`, for a basis `(bₖ)` of the model fibre of `V₂` and the coordinates `gₖ` of
`z ↦ G z v` (`Bundle.Trivialization.mapCLM_chartTestCLM`). Near a point of the chart target, with
the `gₖ` extended smoothly, the component of `T ∘ ϕ` along `v` is therefore `∑ₖ gₖ Sₖ` for the
components `Sₖ` of `T` along the `bₖ`
(`TauCeti.BundleTest.exists_chart_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM`),
and invariant notions of local regularity are preserved by smooth multiples and finite sums. The
same chart computation shows that `T ∘ ϕ` preserves microlocal regularity, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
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

omit [I.Boundaryless] [LindelofSpace M] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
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

omit [I.Boundaryless] [LindelofSpace M] in
include hcs in
/-- **The components of `T ∘ ϕ` near a point of a chart.** Near every point `y` of the target of a
smooth chart `c` with smooth inverse and frames `t₁`, `t₂` over its source, there are an open
neighbourhood `B` of `y` in the chart target and smooth functions `gₖ` on the model space such
that over `B`, for every functional `T` on the bundle tests of `V₂`, the component along `v` of
`T ∘ ϕ` is `∑ₖ gₖ Sₖ`, for the components `Sₖ` of `T` along the vectors of the basis
`Module.finBasis ℝ F₂`. -/
private theorem exists_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM {y : E}
    (hy : y ∈ c.target) (v : F₁) :
    ∃ (B : Opens E) (g : Fin (Module.finrank ℝ F₂) → E → ℝ), (∀ k, ContDiff ℝ ∞ (g k)) ∧
      y ∈ B ∧ B ≤ ⟨c.target, c.open_target⟩ ∧ ∀ T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜,
        (restrictCLM (t₁.chartComponent c hc hct₁
            ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) v) :
          𝓓'(B, ℂ)) =
          ∑ k, Distribution.smulLeftCLM _ _ ⊤ (g k)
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
  simp only [restrictCLM_apply, chartComponent_apply, Distribution.smulLeftCLM_apply_apply,
    _root_.sum_apply, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  rw [← map_sum, ← map_sum]
  congr 2
  refine mapCLM_chartTestCLM (hϕ := hϕ) t₁ t₂ (hc := hc) (hct₁ := hct₁) (hct₂ := hct₂) b v _ _
    fun k z ↦ ?_
  simp only [TestFunction.coe_monoCLM_of_le le_rfl hBt, TestFunction.smulLeftCLM_apply_apply (hg _),
    smul_eq_mul]
  by_cases hz : φ z = 0
  · simp [hz]
  · rw [hgB k (φ.tsupport_subset (subset_tsupport _ hz))]

end Bundle.Trivialization

namespace TauCeti.BundleTest

open Bundle.Trivialization

variable {T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜} {x : M}

variable (ϕ) in
omit [I.Boundaryless] [LindelofSpace M] in
/-- **The components of `T ∘ ϕ` in a chart at a point.** If `x` lies in the source of some smooth
chart into `E` with smooth inverse, as every interior point does, then it lies in the source of such
a chart `c` whose source lies over the base sets of the frames `trivializationAt` of `V₁` and `V₂`
at `x`, such that for every `v`, near `c x`, the component along `v` of the composite `T ∘ ϕ` for
every functional `T` on the bundle tests of `V₂` is `∑ₖ gₖ Sₖ`, for smooth functions `gₖ` and the
components `Sₖ` of `T` along the vectors of the basis `Module.finBasis ℝ F₂`. -/
theorem exists_chart_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM
    {c₀ : OpenPartialHomeomorph M E} (hc₀ : ContMDiffOn I 𝓘(ℝ, E) ∞ c₀ c₀.source)
    (hcs₀ : ContMDiffOn 𝓘(ℝ, E) I ∞ c₀.symm c₀.target) (hx₀ : x ∈ c₀.source) :
    ∃ (c : OpenPartialHomeomorph M E) (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
      (_ : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
      (hct₁ : c.source ⊆ (trivializationAt F₁ V₁ x).baseSet)
      (hct₂ : c.source ⊆ (trivializationAt F₂ V₂ x).baseSet), x ∈ c.source ∧ ∀ v : F₁,
        ∃ (B : Opens E) (g : Fin (Module.finrank ℝ F₂) → E → ℝ), (∀ k, ContDiff ℝ ∞ (g k)) ∧
          c x ∈ B ∧ B ≤ ⟨c.target, c.open_target⟩ ∧ ∀ T : BundleTest I F₂ V₂ →L_c[ℝ] 𝕜,
            (restrictCLM ((trivializationAt F₁ V₁ x).chartComponent c hc hct₁
                ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) v) :
              𝓓'(B, ℂ)) =
              ∑ k, Distribution.smulLeftCLM _ _ ⊤ (g k) (restrictCLM
                ((trivializationAt F₂ V₂ x).chartComponent c hc hct₂ T
                  (Module.finBasis ℝ F₂ k))) := by
  -- Restrict the given chart to the intersection of the base sets of the two frames.
  have hU := (trivializationAt F₁ V₁ x).open_baseSet.inter (trivializationAt F₂ V₂ x).open_baseSet
  let c := c₀.restrOpen _ hU
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := hc₀.mono inter_subset_left
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := hcs₀.mono inter_subset_left
  have hct₁ : c.source ⊆ (trivializationAt F₁ V₁ x).baseSet := fun _ h ↦ h.2.1
  have hct₂ : c.source ⊆ (trivializationAt F₂ V₂ x).baseSet := fun _ h ↦ h.2.2
  have hx : x ∈ c.source :=
    ⟨hx₀, mem_baseSet_trivializationAt F₁ V₁ x, mem_baseSet_trivializationAt F₂ V₂ x⟩
  exact ⟨c, hc, hcs, hct₁, hct₂, hx, fun v ↦
    exists_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM (𝕜 := 𝕜) (hϕ := hϕ) _ _
      (hc := hc) (hcs := hcs) (hct₁ := hct₁) (hct₂ := hct₂) (c.map_source hx) v⟩

omit [I.Boundaryless] [LindelofSpace M] in
/-- For an invariant notion of local regularity `Q`, if a functional `T` on the bundle tests of `V₂`
satisfies `Q` near a point, so does `T ∘ ϕ` for a smooth bundle map `ϕ`, acting on tests by
`TauCeti.BundleTest.mapCLM`. -/
theorem IsLocallyAt.precompCompactConvergenceCLM_mapCLM
    {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hQ : IsInvariantLocalRegularity Q)
    (h : IsLocallyAt Q T x) :
    IsLocallyAt Q ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 T) x := by
  obtain ⟨_, _, _, hc₀, hcs₀, _, hx₀, _⟩ := isLocallyAt_def.1 h
  obtain ⟨c, hc, hcs, hct₁, hct₂, hx, hcomp⟩ :=
    exists_chart_restrictCLM_chartComponent_precompCompactConvergenceCLM_mapCLM (𝕜 := 𝕜) ϕ hϕ
      hc₀ hcs₀ hx₀
  have hT := (isLocallyAt_iff hQ T hc hcs hct₂ hx).1 h
  refine (isLocallyAt_iff hQ _ hc hcs hct₁ hx).2 fun v ↦ ?_
  obtain ⟨B, g, hg, hyB, hBt, hB⟩ := hcomp v
  rw [← hQ.restrictCLM_iff hBt hyB, hB T]
  exact hQ.toIsLocalRegularity.sum hyB fun k _ ↦
    hQ.smulLeftCLM (hg k) ((hQ.restrictCLM_iff hBt hyB).2 (hT _))

include hϕ in
/-- For an invariant notion of local regularity `Q`, if a functional `T` on the bundle tests of `V₂`
satisfies `Q` near a point, so does its transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsLocallyAt.localOperatorDualCLM_mapLinearMap
    {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hQ : IsInvariantLocalRegularity Q)
    (h : IsLocallyAt Q T x) :
    IsLocallyAt Q (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x := by
  rw [← precompCompactConvergenceCLM_mapCLM_eq_localOperatorDualCLM]
  exact h.precompCompactConvergenceCLM_mapCLM hϕ hQ

/-- **Smooth bundle maps preserve local regularity of distributional sections.** For an invariant
notion of local regularity `Q`, if a distributional section `T` of `V₁` satisfies `Q` near a point,
so does its image under a smooth section `A` of the hom bundle `Hom(V₁, V₂)`. -/
theorem IsLocallyAt.mapCLM {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    {A : ∀ x, V₁ x →L[ℝ] V₂ x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
      (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] F₂) (E := fun x ↦ V₁ x →L[ℝ] V₂ x) x (A x)))
    {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} (hQ : IsInvariantLocalRegularity Q)
    {T : BundleDistribution I M F₁ V₁ 𝕜} (h : IsLocallyAt Q T x) :
    IsLocallyAt Q (BundleDistribution.mapCLM hA T) x := by
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM_mapLinearMap _ hQ

/-! ### Bundle maps with a smooth right inverse -/

section RightInverse

variable {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)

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


end RightInverse

end TauCeti.BundleTest
