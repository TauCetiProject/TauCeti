/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Regularization
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Barrelled
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ClosedGraph

/-!
# Smoothing operators are continuous from distributional sections to smooth sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres. A locally smoothing operator
`A : Γ_c(E) → Γ(F)` sends every compactly supported distributional section `T` of `E` to a smooth
section `A T` of `F` (`TauCeti.testSectionSmoothingExtension`). This file proves that `A T` depends
continuously on `T`, for the `C^∞` topology on `Γ(F)`: convergence of the distributional sections
`T`, which may be arbitrarily singular, gives convergence of all derivatives of the sections `A T`,
uniformly on compact sets.

The supports have to be controlled. If `A` has the kernel `1` on `ℝⁿ`, then `A T` is the constant
`T(1)`, which is not a continuous function of the compactly supported distribution `T` for the
topology of the space of all distributions. There are two ways to control them:

* the map `T ↦ A (g T)` is continuous on all distributional sections, for a fixed compactly
  supported smooth function `g`
  (`TauCeti.continuous_testSectionSmoothingExtension_smulLeftDualCLM`);
* the map `T ↦ A T` is continuous on the distributional sections supported in a fixed compact set
  (`TauCeti.continuousOn_testSectionSmoothingExtension`). So it is continuous when `M` is compact
  (`TauCeti.continuous_testSectionSmoothingExtension`).

A properly supported smoothing operator `P` acts on all distributional sections, with values in the
smooth sections (`TauCeti.sectionSmoothingExtension`). This map is characterized by
`TauCeti.sectionSmoothingExtension_eq_iff`, extends `P`
(`TauCeti.sectionSmoothingExtension_ofSection`) and is continuous
(`TauCeti.continuous_sectionSmoothingExtension`).

The proof uses neither the kernel of `A` nor estimates. The pairing of `A (g T)` with a dual-density
test `φ` is `T (g Aᵗ φ)`, which is continuous in `T`. The distributional sections form a barrelled
space (`TauCeti.BundleTest.instBarrelledSpaceDual`) and the smooth sections a Fréchet space, so the
closed graph theorem applies (`ContMDiffSection.continuous_of_forall_continuous_ofSection_apply`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (operators with smooth kernels are those which extend continuously from
  compactly supported distributions to smooth functions).
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} (e : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Locally smoothing operators are continuous after a cutoff.** Let `A : Γ_c(E) → Γ(F)` be a
locally smoothing operator and `g` a compactly supported smooth function. Then `T ↦ A (g T)` is
continuous from the distributional sections of `E`, compactly supported or not, to the smooth
sections of `F` with the `C^∞` topology of any covering family of frames. -/
theorem continuous_testSectionSmoothingExtension_smulLeftDualCLM (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous fun T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E ↦
      testSectionSmoothingExtension A hA ⟨BundleTest.smulLeftDualCLM g T,
        BundleTest.mem_compactlySupportedDual.2
          (BundleTest.isCompact_dsupport_smulLeftDualCLM g T hg)⟩ := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  have hg' (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
      BundleTest.smulLeftDualCLM g T ∈
        BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E :=
    BundleTest.mem_compactlySupportedDual.2 (BundleTest.isCompact_dsupport_smulLeftDualCLM g T hg)
  -- For a cutoff `h` equal to `1` near the support of `g`, the pairing with `φ` is `T (g h Aᵗ φ)`.
  obtain ⟨h, hh, hh1⟩ := hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have key (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F)
      (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
      T (BundleTest.smulLeftCLM g
        ((A.restrictScalars ℝ).cutoffTestDensityTranspose h hh φ)) =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W
        (⇑(testSectionSmoothingExtension A hA ⟨_, hg' T⟩)) φ := by
    have hsupp : BundleTest.dsupport (BundleTest.smulLeftDualCLM g T) ⊆ tsupport g :=
      (BundleTest.dsupport_smulLeftDualCLM_subset g T).trans inter_subset_right
    have hh1' : ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport (BundleTest.smulLeftDualCLM g T)), h x = 1 :=
      hh1.filter_mono (nhdsSet_mono hsupp)
    rw [ofSection_testSectionSmoothingExtension,
      LinearMap.extendCompactlySupportedBundleDistribution_apply ⟨_, hg' T⟩ hh hh1' φ,
      BundleTest.smulLeftDualCLM_apply]
  -- The map `T ↦ A (g T)` is linear.
  obtain ⟨L, hL⟩ : ∃ L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      ∀ T, L T = testSectionSmoothingExtension A hA ⟨_, hg' T⟩ :=
    ⟨testSectionSmoothingExtension A hA ∘ₗ LinearMap.codRestrict
      (BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E)
      (BundleTest.smulLeftDualCLM g).toLinearMap hg', fun T ↦ rfl⟩
  have hLc := ContMDiffSection.continuous_of_forall_continuous_ofSection_apply e U hU hcover L
    fun φ ↦ (ContinuousEvalConst.continuous_eval_const _).congr fun T ↦ by rw [hL, ← key φ T]
  exact hLc.congr hL

/-- **Locally smoothing operators are continuous on distributional sections with a common compact
support.** Let `A : Γ_c(E) → Γ(F)` be a locally smoothing operator, not necessarily properly
supported, and `K` a compact set. Then `T ↦ A T` is continuous from the distributional sections of
`E` supported in `K` to the smooth sections of `F` with the `C^∞` topology of any covering family of
frames. -/
theorem continuousOn_testSectionSmoothingExtension (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) {K : Set M} (hK : IsCompact K) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    ContinuousOn (testSectionSmoothingExtension A hA) {T | BundleTest.dsupport T.val ⊆ K} := by
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  obtain ⟨g, hg, hg1⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  refine ((continuous_testSectionSmoothingExtension_smulLeftDualCLM e U hU hcover hA hg).comp
    continuous_subtypeVal).continuousOn.congr fun T hT ↦ ?_
  -- A distributional section supported in `K` is its product with `g`.
  refine congrArg _ (Subtype.ext <| DFunLike.ext _ _ fun s ↦ ?_)
  rw [BundleTest.smulLeftDualCLM_apply]
  refine BundleTest.map_eq_map_of_eventuallyEq T.val ?_
  filter_upwards [hg1.filter_mono (nhdsSet_mono hT)] with x hx
  simp [hx]

/-- **Locally smoothing operators over a compact manifold are continuous** from the distributional
sections of `E`, all of which are compactly supported, to the smooth sections of `F` with the `C^∞`
topology of any covering family of frames. -/
theorem continuous_testSectionSmoothingExtension [CompactSpace M] (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous (testSectionSmoothingExtension A hA) := by
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  simpa using continuousOn_testSectionSmoothingExtension e U hU hcover hA isCompact_univ

/-! ### Properly supported smoothing operators -/

section ProperSupport

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

variable (P) in
/-- **The extension of a properly supported smoothing operator** `P : Γ(E) → Γ(F)` to all
distributional sections `T` of `E`, with values in the smooth sections of `F`. The smooth section
`P T` is the one whose distributional section is the image of `T` under the action
`ContinuousLinearMap.extendBundleDistributionCLM` of `P` on distributional sections
(`TauCeti.ofSection_sectionSmoothingExtension`). The map is real linear, since distributional
sections are real functionals. -/
noncomputable def sectionSmoothingExtension
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hP0 : P ∈ sectionClassicalPseudodifferentialOperators 0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  LinearMap.codRestrictOfInjective
    (BundleTest.sectionPseudodifferentialCLM P hP0).extendBundleDistributionCLM.toLinearMap
    (BundleDistribution.ofContMDiffSection _ W F) BundleDistribution.ofContMDiffSection_injective
    fun T ↦ BundleDistribution.mem_range_ofContMDiffSection_iff.2 <|
      BundleTest.singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty
        hP0 hP T

/-- The distributional section of the smooth section `P T` is the image of `T` under the action of
`P` on distributional sections, where `P` is regarded as an operator of any order `m`. -/
theorem ofSection_sectionSmoothingExtension {m : ℝ}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(sectionSmoothingExtension P hP T)) =
      (BundleTest.sectionPseudodifferentialCLM P hPm).extendBundleDistributionCLM T := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  -- The action of `P` on bundle tests does not depend on the order.
  have h : BundleTest.sectionPseudodifferentialCLM P hPm =
      BundleTest.sectionPseudodifferentialCLM P
        (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
          0 hP) :=
    ContinuousLinearMap.ext fun s ↦ by
      simp only [BundleTest.sectionPseudodifferentialCLM_eq_testLinearMap]
  rw [← BundleDistribution.ofContMDiffSection_apply, h]
  exact LinearMap.codRestrictOfInjective_comp_apply ..

/-- The smooth section `P T` is the only one whose distributional section is the image of `T` under
the action of `P`. -/
theorem sectionSmoothingExtension_eq_iff {m : ℝ}
    (hPm : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} :
    sectionSmoothingExtension P hP T = u ↔
      (BundleTest.sectionPseudodifferentialCLM P hPm).extendBundleDistributionCLM T =
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑u) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← BundleDistribution.ofContMDiffSection_injective.eq_iff,
    BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply,
    ofSection_sectionSmoothingExtension hPm]

/-- **Agreement on smooth inputs.** The extension of a properly supported smoothing operator `P` to
distributional sections sends the distributional section of a smooth section `u` to `P u`. -/
@[simp]
theorem sectionSmoothingExtension_ofSection
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionSmoothingExtension P hP (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑u)) =
      P u :=
  (sectionSmoothingExtension_eq_iff
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      0 hP) hP).2
    (BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection _ u)

/-- **Properly supported smoothing operators are continuous from distributional sections to smooth
sections.** If `P : Γ(E) → Γ(F)` is a properly supported smoothing operator, then `T ↦ P T` is
continuous from the distributional sections of `E` to the smooth sections of `F` with the `C^∞`
topology of any covering family of frames. -/
theorem continuous_sectionSmoothingExtension (hcover : ∀ x, ∃ i, x ∈ U i)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous (sectionSmoothingExtension P hP) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  refine ContMDiffSection.continuous_of_forall_continuous_ofSection_apply e U hU hcover _
    fun φ ↦ ?_
  simp_rw [ofSection_sectionSmoothingExtension
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      0 hP) hP]
  exact (ContinuousEvalConst.continuous_eval_const φ).comp (ContinuousLinearMap.continuous _)

end ProperSupport

end TauCeti
