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
  (`TauCeti.continuous_testSectionSmoothingExtension_cutoffDualCLM`);
* the map `T ↦ A T` is continuous on the distributional sections supported in a fixed compact set
  (`TauCeti.continuousOn_testSectionSmoothingExtension`). So it is continuous when `M` is compact
  (`TauCeti.continuous_testSectionSmoothingExtension`).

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
theorem continuous_testSectionSmoothingExtension_cutoffDualCLM (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous fun T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E ↦
      testSectionSmoothingExtension A hA (BundleTest.cutoffDualCLM g hg T) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  -- The pairing of `A (g T)` with a dual-density test `φ` is `T (g Aᵗ φ)`.
  refine ContMDiffSection.continuous_of_forall_continuous_ofSection_apply e U hU hcover
    (testSectionSmoothingExtension A hA ∘ₗ (BundleTest.cutoffDualCLM g hg).toLinearMap) fun φ ↦
      (ContinuousEvalConst.continuous_eval_const
        ((A.restrictScalars ℝ).cutoffTestDensityTranspose g hg φ)).congr fun T ↦ ?_
  rw [LinearMap.comp_apply, ofSection_testSectionSmoothingExtension]
  exact (LinearMap.extendCompactlySupportedBundleDistribution_cutoffDualCLM_apply hg T φ).symm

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
  refine ((continuous_testSectionSmoothingExtension_cutoffDualCLM e U hU hcover hA hg).comp
    continuous_subtypeVal).continuousOn.congr fun T hT ↦ ?_
  -- A distributional section supported in `K` is its product with `g`.
  exact congrArg _ (BundleTest.cutoffDualCLM_coe_eq_self hg
    (hg1.filter_mono (nhdsSet_mono hT))).symm

/-- **Locally smoothing operators over a compact manifold are continuous** from the distributional
sections of `E`, all of which are compactly supported, to the smooth sections of `F` with the `C^∞`
topology of any covering family of frames. -/
theorem continuous_testSectionSmoothingExtension [CompactSpace M] (hcover : ∀ x, ∃ i, x ∈ U i)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    Continuous (testSectionSmoothingExtension A hA) := by
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  simpa using continuousOn_testSectionSmoothingExtension e U hU hcover hA isCompact_univ

end TauCeti
