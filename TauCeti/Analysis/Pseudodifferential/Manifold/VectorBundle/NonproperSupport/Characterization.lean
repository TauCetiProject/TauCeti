/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing.Characterization
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Dense

/-!
# Smoothing operators are characterized by regularizing distributions

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and let `A : Γ_c(E) → Γ(F)` be a linear map, with no
condition on supports. This file proves that the following are equivalent, for `n ≠ 0`:

* `A` is locally smoothing: `f A g` has order `-∞` for all compactly supported smooth `f`, `g`;
* `A` extends to a linear map from the compactly supported distributional sections of `E` to the
  smooth sections of `F` which is continuous on the distributional sections supported in each fixed
  compact set, for the `C^∞` topology on the smooth sections
  (`TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_continuousOn`);
* `A` has a density transpose, and its action on compactly supported distributional sections takes
  values in the smooth sections; no continuity is assumed
  (`TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_mem_range`).

The extension is unique (`TauCeti.eq_testSectionSmoothingExtension_of_continuousOn`), because the
bundle tests are dense in the distributional sections
(`TauCeti.BundleDistribution.denseRange_ofSection`). The locally smoothing operators are also the
integral operators with smooth kernels
(`mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral` in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.SmoothKernel`), so this
is Hörmander's characterization of the operators with smooth kernels.

The supports are controlled by cutoffs. For compactly supported `g` the map `T ↦ L (g T)` is defined
on all distributional sections, and `χ A g` is properly supported for compactly supported `χ`, so
the case of properly supported operators applies
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_continuous_ofSection_apply`).

## Main results

* `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_of_forall_exists_continuous`: `A` is
  locally smoothing if each `A g` extends weakly continuously to all distributional sections.
* `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_continuousOn` and
  `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_mem_range`: the
  equivalences above. The implications to locally smoothing hold for all `n`
  (`TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_of_continuousOn`,
  `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_of_forall_mem_range`).
* `TauCeti.eq_testSectionSmoothingExtension_of_continuousOn`: uniqueness of the extension.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2, Theorem 5.2.6 (operators with smooth kernels are those which extend
  continuously from compactly supported distributions to smooth functions).
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Operators regularizing distributions after cutoffs are locally smoothing.** Let
`A : Γ_c(E) → Γ(F)` be a linear map such that, for every compactly supported smooth function `g`,
the operator `u ↦ A (g u)` extends to a linear map `L` from the distributional sections of `E` to
the smooth sections of `F` for which `∫ φ (L T)` depends continuously on `T` for each dual-density
test `φ`. Then `A` is locally smoothing. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_of_forall_exists_continuous
    (h : ∀ (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hg : HasCompactSupport g),
      ∃ L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        (∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
          Continuous fun T ↦ BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(L T)) φ) ∧
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          L (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑u)) =
            A (BundleTest.cutoff V E g hg u)) :
    A ∈ testSectionSmoothingPseudodifferentialOperators := by
  refine mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem.2
    fun f g hf hg ↦ ?_
  obtain ⟨χ, hχ, hχ1⟩ := hf.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  obtain ⟨θ, hθ, hθ1⟩ := hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have hχ' : HasCompactSupport (ContMDiffMap.ofReal χ) := ContMDiffMap.hasCompactSupport_ofReal.2 hχ
  have hθ' : HasCompactSupport (ContMDiffMap.ofReal θ) := ContMDiffMap.hasCompactSupport_ofReal.2 hθ
  -- It suffices to treat the compression `χ A θ` by real cutoffs, which are `1` near the supports.
  have hχf (x : M) (hx : x ∈ tsupport f) : ContMDiffMap.ofReal χ x = 1 := by
    rw [ContMDiffMap.ofReal_apply, hχ1.self_of_nhdsSet x hx, Complex.ofReal_one]
  have hθg (x : M) (hx : x ∈ tsupport g) : ContMDiffMap.ofReal θ x = 1 := by
    rw [ContMDiffMap.ofReal_apply, hθ1.self_of_nhdsSet x hx, Complex.ofReal_one]
  rw [← smul_comp_smul_comp_cutoff hθ' hg hχf hθg]
  refine smul_mem_sectionSmoothingPseudodifferentialOperators
    (comp_smul_mem_sectionSmoothingPseudodifferentialOperators ?_ g) f
  obtain ⟨L, hL, hLA⟩ := h θ hθ
  have hP : IsSectionProperlySupported
      (ContMDiffMap.ofReal χ • (A ∘ₗ BundleTest.cutoff V E (ContMDiffMap.ofReal θ) hθ')) := by
    obtain ⟨χ₁, _, hχ₁1⟩ := hχ'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
    obtain ⟨θ₁, hθ₁, hθ₁1⟩ := hθ'.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
    rw [← smul_comp_smul_comp_cutoff hθ₁ hθ' (fun x hx ↦ hχ₁1.self_of_nhdsSet x hx)
      fun x hx ↦ hθ₁1.self_of_nhdsSet x hx]
    exact isSectionProperlySupported_smul_comp_comp_smul hχ' hθ' _
  let L' : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    { toFun T := χ • L T
      map_add' S T := by rw [map_add, smul_add]
      map_smul' a T := by rw [map_smul, RingHom.id_apply, smul_comm] }
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_continuous_ofSection_apply hP
    (L := L') (fun φ ↦ ?_) fun u ↦ ?_
  · refine (hL (BundleTest.smulLeftCLM χ φ)).congr fun T ↦ ?_
    rw [← BundleTest.smulLeftDualCLM_apply, BundleDistribution.smulLeftDualCLM_ofSection]
    simp [L']
  · have hc : BundleTest.cutoff V E (ContMDiffMap.ofReal θ) hθ' u = BundleTest.cutoff V E θ hθ u :=
      BundleTest.ext fun x ↦ by
        rw [BundleTest.cutoff_apply, BundleTest.cutoff_apply, ContMDiffMap.ofReal_apply]
        exact algebraMap_smul ℂ (θ x) (u x)
    ext x
    simp [L', hLA, hc]

omit [FiniteDimensional ℂ V] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ V E] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- A map which is continuous on the distributional sections with a common compact support is
weakly continuous on all distributional sections after a cutoff. -/
private theorem continuous_ofSection_apply_cutoffDualCLM {ι : Type*}
    (e : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {L : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hL : letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
      ∀ K : Set M, IsCompact K → ContinuousOn L {T | BundleTest.dsupport T.val ⊆ K})
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    Continuous fun T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E ↦
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W
        (⇑(L (BundleTest.cutoffDualCLM g hg T))) φ := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  exact (BundleDistribution.continuous_ofSection_apply e U hU hcover φ).comp <|
    (hL _ hg.isCompact).comp_continuous (BundleTest.cutoffDualCLM g hg).continuous
      (BundleTest.dsupport_cutoffDualCLM_subset hg)

/-- **Operators regularizing compactly supported distributions are locally smoothing.** If a linear
map `A : Γ_c(E) → Γ(F)` extends to a linear map `L` from the compactly supported distributional
sections of `E` to the smooth sections of `F`, continuous on the distributional sections supported
in each compact set, then `A` is locally smoothing. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_of_continuousOn {ι : Type*}
    (e : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i)
    {L : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hL : letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
      ∀ K : Set M, IsCompact K → ContinuousOn L {T | BundleTest.dsupport T.val ⊆ K})
    (hLA : ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      L ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑t),
        BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ = A t) :
    A ∈ testSectionSmoothingPseudodifferentialOperators :=
  mem_testSectionSmoothingPseudodifferentialOperators_of_forall_exists_continuous
    fun g hg ↦ ⟨L ∘ₗ (BundleTest.cutoffDualCLM g hg).toLinearMap,
      continuous_ofSection_apply_cutoffDualCLM e U hU hcover hL hg, fun u ↦ by
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          BundleDistribution.cutoffDualCLM_ofSection, hLA]⟩

/-- **Operators sending compactly supported distributions to smooth sections are locally
smoothing.** Let `A : Γ_c(E) → Γ(F)` be a linear map with a density transpose. If `A T` is a smooth
section for every compactly supported distributional section `T` of `E`, then `A` is locally
smoothing. No continuity of `T ↦ A T` is assumed; for `n ≠ 0`, continuity on the distributional
sections supported in a fixed compact set follows
(`TauCeti.continuousOn_testSectionSmoothingExtension`). -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_of_forall_mem_range
    (hA : ∃ B, (A.restrictScalars ℝ).IsTestDensityTranspose B)
    (h : ∀ T, (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T ∈
      LinearMap.range (BundleDistribution.ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F)) :
    A ∈ testSectionSmoothingPseudodifferentialOperators := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let L := LinearMap.codRestrictOfInjective _ _ BundleDistribution.ofContMDiffSection_injective h
  have hL (T) : BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(L T)) =
      (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T := by
    rw [← BundleDistribution.ofContMDiffSection_apply]
    exact LinearMap.codRestrictOfInjective_comp_apply ..
  refine mem_testSectionSmoothingPseudodifferentialOperators_of_forall_exists_continuous
    fun g hg ↦ ⟨L ∘ₗ (BundleTest.cutoffDualCLM g hg).toLinearMap, fun φ ↦ ?_, fun u ↦ ?_⟩
  · -- The pairing of `A (g T)` with `φ` is `T (g Aᵗ φ)`.
    refine (ContinuousEvalConst.continuous_eval_const
      ((A.restrictScalars ℝ).cutoffTestDensityTranspose g hg φ)).congr fun T ↦ ?_
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hL,
      LinearMap.extendCompactlySupportedBundleDistribution_cutoffDualCLM_apply]
  · refine BundleDistribution.ofContMDiffSection_injective ?_
    rw [BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hL,
      BundleDistribution.cutoffDualCLM_ofSection]
    exact LinearMap.extendCompactlySupportedBundleDistribution_ofSection hA _

variable [NeZero n]

/-- **The locally smoothing operators are the operators sending compactly supported distributions to
smooth sections**, among the linear maps `Γ_c(E) → Γ(F)` with a density transpose, on a σ-compact
manifold of positive dimension. The transpose is needed to define the action on distributional
sections, which is `0` by convention when there is none. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_mem_range :
    A ∈ testSectionSmoothingPseudodifferentialOperators ↔
      (∃ B, (A.restrictScalars ℝ).IsTestDensityTranspose B) ∧
        ∀ T, (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T ∈
          LinearMap.range (BundleDistribution.ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) := by
  have (x : M) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E x
  have (x : M) : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E x
  have (x : M) : IsTopologicalAddGroup (F x) := VectorBundle.isTopologicalAddGroup ℝ W F x
  have (x : M) : ContinuousSMul ℝ (F x) := VectorBundle.continuousSMul ℝ W F x
  refine ⟨fun hA ↦ ⟨?_, extendCompactlySupportedBundleDistribution_mem_range_ofContMDiffSection hA⟩,
    fun h ↦ mem_testSectionSmoothingPseudodifferentialOperators_of_forall_mem_range h.1 h.2⟩
  exact exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators
    (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA 0)

variable {ι : Type*} (e : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **The locally smoothing operators are the operators which extend continuously from compactly
supported distributional sections to smooth sections**, on a σ-compact manifold of positive
dimension. Continuity is required on the distributional sections supported in each fixed compact
set, for the `C^∞` topology of any covering family of frames; the constant kernel `1` on `ℝⁿ` shows
that continuity cannot be required without a condition on supports. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_continuousOn
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    A ∈ testSectionSmoothingPseudodifferentialOperators ↔
      ∃ L : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        (∀ K : Set M, IsCompact K → ContinuousOn L {T | BundleTest.dsupport T.val ⊆ K}) ∧
        ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
          L ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑t),
            BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ = A t := by
  have (x : M) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E x
  have (x : M) : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E x
  have (x : M) : IsTopologicalAddGroup (F x) := VectorBundle.isTopologicalAddGroup ℝ W F x
  have (x : M) : ContinuousSMul ℝ (F x) := VectorBundle.continuousSMul ℝ W F x
  refine ⟨fun hA ↦ ⟨testSectionSmoothingExtension A hA,
    fun _ hK ↦ continuousOn_testSectionSmoothingExtension e U hU hcover hA hK, ?_⟩, ?_⟩
  · exact testSectionSmoothingExtension_ofSection hA
  · rintro ⟨L, hL, hLA⟩
    exact mem_testSectionSmoothingPseudodifferentialOperators_of_continuousOn e U hU hcover hL hLA

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

/-- **Uniqueness of the extension to distributional sections.** Let `A : Γ_c(E) → Γ(F)` be locally
smoothing. A linear extension of `A` to the compactly supported distributional sections which is
continuous on those supported in each compact set is `TauCeti.testSectionSmoothingExtension A`. -/
theorem eq_testSectionSmoothingExtension_of_continuousOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {L : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hL : letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
      ∀ K : Set M, IsCompact K → ContinuousOn L {T | BundleTest.dsupport T.val ⊆ K})
    (hLA : ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      L ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑t),
        BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ = A t) :
    L = testSectionSmoothingExtension A hA := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  refine LinearMap.ext fun T ↦ BundleDistribution.ofContMDiffSection_injective
    (DFunLike.ext _ _ fun φ ↦ ?_)
  rw [BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply]
  -- For `g = 1` near the support of `T`, compare the maps `S ↦ L (g S)` and `S ↦ A (g S)`.
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  rw [← BundleTest.cutoffDualCLM_coe_eq_self hg hg1]
  refine congrFun (BundleDistribution.denseRange_ofSection.equalizer
    (continuous_ofSection_apply_cutoffDualCLM e U hU hcover hL hg φ)
    (continuous_ofSection_apply_cutoffDualCLM e U hU hcover
      (fun _ hK ↦ continuousOn_testSectionSmoothingExtension e U hU hcover hA hK) hg φ)
    (funext fun u ↦ ?_)) T.val
  have hu := BundleDistribution.cutoffDualCLM_ofSection hg
    (BundleTest.toSection ℝ 𝓘(ℝ, CoordinateSpace n) V E u)
  rw [funext (BundleTest.toSection_apply (𝕜 := ℝ) u)] at hu
  simp only [Function.comp_apply, hu, hLA, testSectionSmoothingExtension_ofSection]

end TauCeti
