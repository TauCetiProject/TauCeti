/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.TestTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Composites of operators from bundle tests to smooth sections

Let `A : Γ_c(W) → Γ(V)` be a linear map from the bundle tests of `W` to the smooth sections of `V`
with a density transpose (`LinearMap.IsTestDensityTranspose`), so that it acts on the compactly
supported distributional sections of `W`
(`LinearMap.extendCompactlySupportedBundleDistribution`). The values of `A` need not have compact
support, so `A` can only be composed with operators satisfying a support condition. This file shows
that the action is compatible with the two composites that are defined:

* on the left, with an operator `Q : Γ(V) → Γ(U)` on all smooth sections:
  `(Q ∘ A) T = Q (A T)`, where `Q` acts on the distributional section `A T`, which need not have
  compact support, through a transpose between the dual-density tests
  (`LinearMap.extendCompactlySupportedBundleDistribution_comp_left`);
* on the right, with a continuous linear map `P : Γ_c(U) → Γ_c(W)` between bundle tests with a
  density transpose which sends the tests supported in each compact set to tests supported in one
  compact set: `(A ∘ P) T = A (P T)`, where
  `P T` has compact support
  (`LinearMap.extendCompactlySupportedBundleDistribution_comp_right`,
  `ContinuousLinearMap.extendBundleDistributionCLM_mem_compactlySupported`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (composition with properly supported kernels) and §6.3.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti Topology
open scoped Manifold ContDiff CompactConvergenceCLM

namespace LinearMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-! ### Density transposes of composites on the right -/

section CompRight

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K] {P : BundleTest K F'' U →L[ℝ] BundleTest J F' W}

/-- If `g = 1` on the support of `P t`, then `∫ (Pᵗ (g Aᵗ φ)) (t) = ∫ φ (A (P t))`. -/
private theorem integralDensity_densityTranspose_cutoff_apply
    (hA : ∃ B, A.IsTestDensityTranspose B) (hP : ∃ S, P.IsDensityTranspose S)
    {g : C^∞⟮J, N; 𝓘(ℝ, ℝ), ℝ⟯} (hg : HasCompactSupport g) (φ : DualDensityTest I M F V)
    (t : BundleTest K F'' U) (ht : ∀ y ∈ closure {y | P t y ≠ 0}, g y = 1) :
    integralDensity (fun z ↦ P.densityTranspose (BundleTest.cutoff (F' →L[ℝ] ℝ)
      (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg (A.testDensityTranspose φ)) z (t z)) =
      integralDensity fun x ↦ φ x (A (P t) x) := by
  rw [ContinuousLinearMap.integralDensity_densityTranspose_apply hP,
    BundleTest.integralDensity_cutoff_apply, integralDensity_testDensityTranspose_apply hA,
    BundleTest.smulLeftCLM_eq_self_of_forall_ne_zero fun y hy ↦ ht y (subset_closure hy)]

variable [T2Space N] [K.Boundaryless] [T2Space L] [SigmaCompactSpace L] [FiniteDimensional ℝ F'']

/-- **Density transposes of composites with a map between bundle tests on the right.** Let
`P : Γ_c(U) → Γ_c(W)` be a continuous linear map between bundle tests with a density transpose,
which sends the tests supported in each compact set to tests supported in one compact set. If
`A : Γ_c(W) → Γ(V)` has a density transpose, then so has `A ∘ P`. -/
theorem exists_isTestDensityTranspose_comp_right (hA : ∃ B, A.IsTestDensityTranspose B)
    (hP : ∃ S, P.IsDensityTranspose S)
    (hPs : ∀ Z : Set L, IsCompact Z → ∃ Z' : Set N, IsCompact Z' ∧ ∀ t : BundleTest K F'' U,
      closure {z | t z ≠ 0} ⊆ Z → closure {y | P t y ≠ 0} ⊆ Z') :
    ∃ B, (A ∘ₗ P.toLinearMap).IsTestDensityTranspose B := by
  refine exists_isTestDensityTranspose fun φ Z hZ ↦ ?_
  obtain ⟨Z', hZ', hPZ⟩ := hPs Z hZ
  obtain ⟨g, hg, hg1⟩ := hZ'.exists_contMDiffMap_one_nhds_hasCompactSupport J
  exact ⟨((BundleTest.ofCompactlySupported K _ _).symm (P.densityTranspose
    (BundleTest.cutoff (F' →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg
      (A.testDensityTranspose φ)))).val, fun t ht ↦
      integralDensity_densityTranspose_cutoff_apply hA hP hg φ t
        fun y hy ↦ hg1.self_of_nhdsSet y (hPZ t ht hy)⟩

end CompRight

section Action

variable {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

variable [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] [FiniteDimensional ℝ F']
  {A : BundleTest J F' W →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ContMDiffVectorBundle ∞ F V I]

/-! ### Composition on the left -/

/-- **The action of a composite with an operator on the left.** Let `Q : Γ(V) → Γ(U)` be a linear
map on all smooth sections, and `R : Γ_c(V) → Γ_c(U)` a continuous linear map between bundle tests
with `∫ (Rᵗ χ) (s) = ∫ χ (Q s)` for every smooth section `s` of `V`, compactly supported or not. If
`A : Γ_c(W) → Γ(V)` has a density transpose, then `(Q ∘ A) T = R (A T)` for every compactly
supported distributional section `T` of `W`. -/
theorem extendCompactlySupportedBundleDistribution_comp_left
    {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] {L : Type*}
    [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold K ∞ L] [T2Space L] [SigmaCompactSpace L]
    {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
    [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
    [ContMDiffVectorBundle ∞ F'' U K]
    (hA : ∃ B, A.IsTestDensityTranspose B) {Q : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮K; F'', U⟯}
    {R : BundleTest I F V →L[ℝ] BundleTest K F'' U}
    (hQ : ∀ χ s, integralDensity (fun x ↦ R.densityTranspose χ x (s x)) =
      integralDensity fun z ↦ χ z (Q s z))
    (T : BundleDistribution.compactlySupported J N F' W) :
    (Q ∘ₗ A).extendCompactlySupportedBundleDistribution T =
      R.extendBundleDistributionCLM (A.extendCompactlySupportedBundleDistribution T) := by
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport J
  have h := (hA.choose_spec.isTestDensityTranspose_testDensityTranspose.comp_left
    (S := R.densityTranspose.toLinearMap) hQ).testDensityTranspose_eq
  refine DFunLike.ext _ _ fun χ ↦ ?_
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply,
    extendCompactlySupportedBundleDistribution_apply T hg hg1,
    extendCompactlySupportedBundleDistribution_apply T hg hg1]
  refine congrArg _ (BundleTest.ext fun y ↦ ?_)
  simp only [cutoffTestDensityTranspose_apply, h, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

/-! ### Composition on the right -/

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold K ∞ L]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : L → Type*} [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
  [TopologicalSpace (TotalSpace F'' U)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
  [ContMDiffVectorBundle ∞ F'' U K] {P : BundleTest K F'' U →L[ℝ] BundleTest J F' W}

variable [K.Boundaryless] [T2Space L] [SigmaCompactSpace L] [FiniteDimensional ℝ F'']

/-- **The action of a composite with a map between bundle tests on the right.** Under the hypotheses
of `LinearMap.exists_isTestDensityTranspose_comp_right`, `(A ∘ P) T = A (P T)` for every compactly
supported distributional section `T` of `U`. -/
theorem extendCompactlySupportedBundleDistribution_comp_right
    (hA : ∃ B, A.IsTestDensityTranspose B) (hP : ∃ S, P.IsDensityTranspose S)
    (hPs : ∀ Z : Set L, IsCompact Z → ∃ Z' : Set N, IsCompact Z' ∧ ∀ t : BundleTest K F'' U,
      closure {z | t z ≠ 0} ⊆ Z → closure {y | P t y ≠ 0} ⊆ Z')
    (T : BundleDistribution.compactlySupported K L F'' U) :
    (A ∘ₗ P.toLinearMap).extendCompactlySupportedBundleDistribution T =
      A.extendCompactlySupportedBundleDistribution ⟨P.extendBundleDistributionCLM T.val,
        P.extendBundleDistributionCLM_mem_compactlySupported hP hPs T⟩ := by
  have : LocallyCompactSpace L := Manifold.locallyCompact_of_finiteDimensional K
  have hT := BundleTest.mem_compactlySupportedDual.1 T.property
  have hPT := P.extendBundleDistributionCLM_mem_compactlySupported hP hPs T
  -- Cutoffs `h` near the support of `T`, and `g` near that of `P T` and the supports of the `P t`
  -- for the tests `t` supported in a compact neighbourhood `Y` of the support of `T`.
  obtain ⟨Y, hY, hTY⟩ := exists_compact_superset hT
  obtain ⟨Z', hZ', hPY⟩ := hPs Y hY
  obtain ⟨h, hh, hh1⟩ := hT.exists_contMDiffMap_one_nhds_hasCompactSupport K
  obtain ⟨g, hg, hg1⟩ := (hZ'.union (BundleTest.mem_compactlySupportedDual.1
    hPT)).exists_contMDiffMap_one_nhds_hasCompactSupport J
  refine DFunLike.ext _ _ fun φ ↦ ?_
  refine (extendCompactlySupportedBundleDistribution_apply T hh hh1 φ).trans (Eq.trans ?_
    (extendCompactlySupportedBundleDistribution_apply ⟨_, hPT⟩ hg
      (hg1.filter_mono (nhdsSet_mono subset_union_right)) φ).symm)
  refine Eq.trans ?_ (P.extendBundleDistributionCLM_apply T.val _).symm
  refine BundleTest.map_eq_map_of_eventuallyEq T.val ?_
  filter_upwards [hh1, isOpen_interior.mem_nhdsSet.2 hTY] with z hz hzY
  have hgA : A.cutoffTestDensityTranspose g hg φ = BundleTest.cutoff (F' →L[ℝ] ℝ)
      (fun y ↦ W y →L[ℝ] DensityBundle J N y) g hg (A.testDensityTranspose φ) :=
    BundleTest.ext fun y ↦ by rw [cutoffTestDensityTranspose_apply, BundleTest.cutoff_apply]
  rw [cutoffTestDensityTranspose_apply, hz, one_smul, hgA]
  refine eqOn_of_forall_integralDensity_apply_eq (τ := ((BundleTest.ofCompactlySupported K _ _).symm
    (P.densityTranspose (BundleTest.cutoff (F' →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) g
      hg (A.testDensityTranspose φ)))).val) isOpen_interior (fun t ht ↦ ?_) z hzY
  exact (integralDensity_testDensityTranspose_apply (exists_isTestDensityTranspose_comp_right hA hP
      hPs) φ t).trans
    (integralDensity_densityTranspose_cutoff_apply hA hP hg φ t fun y hy ↦
      hg1.self_of_nhdsSet y (.inl (hPY t (ht.trans interior_subset) hy))).symm

end Action

end LinearMap
