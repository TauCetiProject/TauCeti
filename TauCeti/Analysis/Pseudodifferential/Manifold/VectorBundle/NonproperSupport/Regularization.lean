/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Distribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Locally smoothing operators regularize compactly supported distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres. A locally smoothing operator
`A : Γ_c(E) → Γ(F)` (`TauCeti.testSectionSmoothingPseudodifferentialOperators`), that is, an
operator on bundle tests which is pseudodifferential of every real order, need not be properly
supported, so it acts only on the distributional sections `T` of `E` with compact support
(`LinearMap.extendCompactlySupportedBundleDistribution`). This file proves that `A T` is a smooth
section of `F`, and constructs the resulting linear map `T ↦ A T` from the compactly supported
distributional sections of `E` to `Γ(F)` (`TauCeti.testSectionSmoothingExtension`).

For a measure on `M` with a smooth nonvanishing density in every chart, the locally smoothing
operators are the integral operators with smooth kernels
(`mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.SmoothKernel`). The
proofs here do not use the kernel. The formula for `A T` in terms of it is
`TauCeti.apply_testSectionSmoothingExtension_eq_kernelDualDensity`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.KernelFormula`.

Every classical pseudodifferential operator `A`, without proper support, is a properly supported one
`P` plus a locally smoothing operator
(`TauCeti.exists_mem_sub_comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators`). So
`A T` and `P T` differ by a smooth section, and the microlocal elliptic regularity of `P` passes to
`A`.

## Main definitions and results

* `TauCeti.singularSupport_extendCompactlySupportedBundleDistribution_eq_empty`: `A T` has empty
  singular support if `A` is locally smoothing.
* `TauCeti.testSectionSmoothingExtension`: the smooth section `A T`, linear in `T`. It is
  characterized by `TauCeti.testSectionSmoothingExtension_eq_iff` and by its pairings with the
  dual-density tests (`TauCeti.integralDensity_testSectionSmoothingExtension`). It extends `A`
  (`TauCeti.testSectionSmoothingExtension_ofSection`), is linear in `A`
  (`TauCeti.testSectionSmoothingExtension_add`, `TauCeti.testSectionSmoothingExtension_neg`,
  `TauCeti.testSectionSmoothingExtension_sub`, `TauCeti.testSectionSmoothingExtension_smul`) and is
  compatible with composition with properly supported operators on either side
  (`TauCeti.testSectionSmoothingExtension_comp_left`,
  `TauCeti.testSectionSmoothingExtension_comp_testLinearMap`). For the restriction of a properly
  supported smoothing operator `P` to bundle tests it agrees with the action of `P` on all
  distributional sections (`TauCeti.testSectionSmoothingExtension_comp_toSection`).
* `TauCeti.extendCompactlySupportedBundleDistribution_sub_mem_range_ofContMDiffSection`: if
  `A - A'` is locally smoothing, then `A T - A' T` is a smooth section, for any linear maps `A` and
  `A'` from the bundle tests of `E` to `Γ(F)`. So `A T` and `A' T` have the same wave front sets and
  the same `H^s` wave front sets
  (`TauCeti.waveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem`,
  `TauCeti.sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem`).
* `TauCeti.waveFrontSet_subset_waveFrontSet_extendCompactlySupportedBundleDistribution_union`,
  `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_union`:
  **microlocal elliptic regularity without proper support**,
  `WF(T) ⊆ WF(A T) ∪ Char(P) ∪ -Char(P)` and `WF_{s + m}(T) ⊆ WF_s(A T) ∪ Char(P) ∪ -Char(P)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (operators with smooth kernels are those which extend continuously from
  compactly supported distributions to smooth functions).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators on manifolds modulo operators with smooth kernel, and the wave front
  set of `A u`).
-/

public section

noncomputable section

open Bundle Set Topology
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
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-! ### Smoothness of the image -/

/-- **Locally smoothing operators regularize distributional sections.** If `A : Γ_c(E) → Γ(F)` is
locally smoothing, not necessarily properly supported, then the image `A T` of every compactly
supported distributional section `T` of `E` has empty singular support. -/
theorem singularSupport_extendCompactlySupportedBundleDistribution_eq_empty
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n)
      ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) = ∅ := by
  refine BundleTest.singularSupport_eq_empty_iff_waveFrontSet_eq_empty.2 <|
    eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  have hA0 := mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA 0
  obtain ⟨f, hf, hf1⟩ := (isCompact_singleton (x :=
    p.proj)).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  -- Near the base point, `A T` is `(f A g) T`, where `f A g` is properly supported of order `-∞`.
  rw [← BundleTest.mem_waveFrontSet_smulLeftDualCLM_iff (f := f)
      (by simp [hf1.self_of_nhdsSet p.proj rfl]),
    smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq hA0 hf hg T hg1,
    BundleTest.singularSupport_eq_empty_iff_waveFrontSet_eq_empty.1
      (BundleTest.singularSupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM_eq_empty
        _ (mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem.1 hA
          _ _ (ContMDiffMap.hasCompactSupport_ofReal.2 hf) _) T.val)] at hp
  exact hp

/-- **Locally smoothing operators send compactly supported distributional sections to smooth
sections.** -/
theorem extendCompactlySupportedBundleDistribution_mem_range_ofContMDiffSection
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T ∈
      LinearMap.range (BundleDistribution.ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) :=
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  BundleDistribution.mem_range_ofContMDiffSection_iff.2
    (singularSupport_extendCompactlySupportedBundleDistribution_eq_empty hA T)

/-! ### The extension with values in smooth sections -/

variable (A) in
/-- **The extension of a locally smoothing operator** `A : Γ_c(E) → Γ(F)` to the compactly supported
distributional sections `T` of `E`, with values in the smooth sections of `F`. The smooth section
`A T` is the one whose distributional section is
`LinearMap.extendCompactlySupportedBundleDistribution`
(`TauCeti.ofSection_testSectionSmoothingExtension`). The map is real linear, since distributional
sections are real functionals. -/
def testSectionSmoothingExtension (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  LinearMap.codRestrictOfInjective (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution
    (BundleDistribution.ofContMDiffSection _ W F) BundleDistribution.ofContMDiffSection_injective
    (extendCompactlySupportedBundleDistribution_mem_range_ofContMDiffSection hA)

/-- The distributional section of the smooth section `A T` is the image of `T` under the action of
`A` on compactly supported distributional sections. -/
@[simp]
theorem ofSection_testSectionSmoothingExtension
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W
        (⇑(testSectionSmoothingExtension A hA T)) =
      (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← BundleDistribution.ofContMDiffSection_apply]
  exact LinearMap.codRestrictOfInjective_comp_apply ..

/-- The smooth section `A T` is the only one whose distributional section is the image of `T` under
the action of `A`. -/
theorem testSectionSmoothingExtension_eq_iff
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} :
    testSectionSmoothingExtension A hA T = u ↔
      (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T =
        BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑u) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← BundleDistribution.ofContMDiffSection_injective.eq_iff,
    BundleDistribution.ofContMDiffSection_apply, BundleDistribution.ofContMDiffSection_apply,
    ofSection_testSectionSmoothingExtension]

/-- **The pairings of `A T` with the dual-density tests**: `∫ φ (A T) = T (g Aᵗ φ)`, for any
compactly supported smooth function `g` equal to `1` near the support of `T`. -/
theorem integralDensity_testSectionSmoothingExtension
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hg : HasCompactSupport g) (hg1 : ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport T.val), g x = 1)
    (φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F) :
    integralDensity (fun x ↦ φ x (testSectionSmoothingExtension A hA T x)) =
      T.val ((A.restrictScalars ℝ).cutoffTestDensityTranspose g hg φ) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  rw [← LinearMap.extendCompactlySupportedBundleDistribution_apply T hg hg1,
    ← ofSection_testSectionSmoothingExtension hA]
  exact (BundleDistribution.ofSection_apply ((testSectionSmoothingExtension A hA
    T).contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, CoordinateSpace n)) φ).symm

/-- **Agreement on smooth inputs.** The extension of a locally smoothing operator `A` to compactly
supported distributional sections sends the distributional section of a test `t` to `A t`. -/
@[simp]
theorem testSectionSmoothingExtension_ofSection
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    testSectionSmoothingExtension A hA ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑t),
      BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ = A t :=
  (testSectionSmoothingExtension_eq_iff hA).2
    (extendCompactlySupportedBundleDistribution_ofSection_of_mem
      (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA 0) t)

/-- **The extension of a sum** of locally smoothing operators is the sum of their extensions. -/
theorem testSectionSmoothingExtension_add
    {A' : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (hA' : A' ∈ testSectionSmoothingPseudodifferentialOperators) :
    testSectionSmoothingExtension (A + A') (add_mem hA hA') =
      testSectionSmoothingExtension A hA + testSectionSmoothingExtension A' hA' := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine LinearMap.ext fun T ↦ (testSectionSmoothingExtension_eq_iff _).2 ?_
  rw [LinearMap.restrictScalars_add, LinearMap.extendCompactlySupportedBundleDistribution_add
      (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators
        (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA 0))
      (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators
        (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA' 0)),
    LinearMap.add_apply, LinearMap.add_apply, ← BundleDistribution.ofContMDiffSection_apply,
    map_add, BundleDistribution.ofContMDiffSection_apply,
    BundleDistribution.ofContMDiffSection_apply, ofSection_testSectionSmoothingExtension,
    ofSection_testSectionSmoothingExtension]

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [∀ x, IsTopologicalAddGroup (G x)]
  [∀ x, ContinuousSMul ℝ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]

/-- **Composition with a properly supported operator on the left**: `(Q ∘ A) T = Q (A T)` as smooth
sections, for `A : Γ_c(E) → Γ(F)` locally smoothing and `Q : Γ(F) → Γ(G)` a properly supported
classical pseudodifferential operator. -/
theorem testSectionSmoothingExtension_comp_left
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    testSectionSmoothingExtension (Q ∘ₗ A)
        (comp_mem_testSectionSmoothingPseudodifferentialOperators_of_right hQ hA) T =
      Q (testSectionSmoothingExtension A hA T) := by
  rw [testSectionSmoothingExtension_eq_iff,
    extendCompactlySupportedBundleDistribution_comp_left hQ
      (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hA 0),
    ← ofSection_testSectionSmoothingExtension hA,
    BundleTest.extendBundleDistributionCLM_sectionPseudodifferentialCLM_ofSection]

/-- **Composition with a properly supported operator on the right**: `(B ∘ P) T = B (P T)` as smooth
sections, for `B : Γ_c(F) → Γ(G)` locally smoothing and `P : Γ(E) → Γ(F)` a properly supported
classical pseudodifferential operator, for which `P T` has compact support. -/
theorem testSectionSmoothingExtension_comp_testLinearMap
    {B : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hB : B ∈ testSectionSmoothingPseudodifferentialOperators)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    testSectionSmoothingExtension
        (B ∘ₗ (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.testLinearMap)
        (comp_testLinearMap_mem_testSectionSmoothingPseudodifferentialOperators hB hP) T =
      testSectionSmoothingExtension B hB
        ⟨(BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T.val,
          BundleTest.mem_compactlySupportedDual.2 <|
            BundleTest.isCompact_dsupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM
              hP (BundleTest.mem_compactlySupportedDual.1 T.property)⟩ := by
  rw [testSectionSmoothingExtension_eq_iff, ofSection_testSectionSmoothingExtension,
    extendCompactlySupportedBundleDistribution_comp_testLinearMap
      (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 hB 0) hP]

end Comp

/-- **The extension of a complex multiple** of a locally smoothing operator: `(c A) T = c (A T)`. -/
theorem testSectionSmoothingExtension_smul (c : ℂ)
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    testSectionSmoothingExtension (c • A) (Submodule.smul_mem _ c hA) =
      c • testSectionSmoothingExtension A hA := by
  -- Multiplication by `c` is a properly supported operator of order `0`.
  refine LinearMap.ext fun T ↦ ?_
  simpa only [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.smul_apply, LinearMap.id_apply]
    using testSectionSmoothingExtension_comp_left
      (Submodule.smul_mem _ c id_mem_sectionClassicalPseudodifferentialOperators) hA T

/-- **The extension of the negative** of a locally smoothing operator is the negative of its
extension. -/
theorem testSectionSmoothingExtension_neg
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    testSectionSmoothingExtension (-A) (neg_mem hA) = -testSectionSmoothingExtension A hA := by
  simpa only [neg_one_smul] using testSectionSmoothingExtension_smul (-1) hA

/-- **The extension of a difference** of locally smoothing operators is the difference of their
extensions. -/
theorem testSectionSmoothingExtension_sub
    {A' : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    (hA' : A' ∈ testSectionSmoothingPseudodifferentialOperators) :
    testSectionSmoothingExtension (A - A') (sub_mem hA hA') =
      testSectionSmoothingExtension A hA - testSectionSmoothingExtension A' hA' := by
  simp_rw [sub_eq_add_neg, ← testSectionSmoothingExtension_neg hA',
    ← testSectionSmoothingExtension_add hA (neg_mem hA')]

/-- **Agreement with the extension of a properly supported smoothing operator.** For a properly
supported smoothing operator `P : Γ(E) → Γ(F)` and a compactly supported distributional section `T`
of `E`, the extension of the restriction of `P` to bundle tests sends `T` to the smooth section
`P T`. -/
theorem testSectionSmoothingExtension_comp_toSection
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    testSectionSmoothingExtension (P ∘ₗ BundleTest.toSection ℂ _ V E)
        (comp_toSection_mem_testSectionSmoothingPseudodifferentialOperators hP) T =
      sectionSmoothingExtension P hP T.val := by
  have hP0 :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hP
  rw [testSectionSmoothingExtension_eq_iff,
    extendCompactlySupportedBundleDistribution_comp_toSection hP0,
    ofSection_sectionSmoothingExtension hP0 hP]

/-! ### The action modulo smooth sections -/

section Modulo

variable {A' : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}

/-- **Operators which agree modulo locally smoothing ones act in the same way modulo smooth
sections.** If `A, A' : Γ_c(E) → Γ(F)` are linear maps such that `A - A'` is locally smoothing, then
`A T - A' T` is a smooth section for every compactly supported distributional section `T` of `E`.
Nothing else is assumed of `A` and `A'`: if one of them has no density transpose, neither has the
other, and `A T = A' T = 0` by convention. -/
theorem extendCompactlySupportedBundleDistribution_sub_mem_range_ofContMDiffSection
    (h : A - A' ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T -
        (A'.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T ∈
      LinearMap.range (BundleDistribution.ofContMDiffSection 𝓘(ℝ, CoordinateSpace n) W F) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hsub : (A - A').restrictScalars ℝ = A.restrictScalars ℝ - A'.restrictScalars ℝ := by
    rw [sub_eq_add_neg, LinearMap.restrictScalars_add, LinearMap.restrictScalars_neg,
      ← sub_eq_add_neg]
  obtain ⟨C, hC⟩ :=
    exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators
      (mem_testSectionSmoothingPseudodifferentialOperators_iff.1 h 0)
  rw [hsub] at hC
  by_cases hA' : ∃ B, (A'.restrictScalars ℝ).IsTestDensityTranspose B
  · obtain ⟨B, hB⟩ := hA'
    have hA := hC.add hB
    rw [sub_add_cancel] at hA
    rw [← LinearMap.sub_apply,
      ← LinearMap.extendCompactlySupportedBundleDistribution_sub ⟨_, hA⟩ ⟨B, hB⟩, ← hsub]
    exact extendCompactlySupportedBundleDistribution_mem_range_ofContMDiffSection h T
  · -- A density transpose of `A` would give one of `A' = A - (A - A')`.
    have hA : ¬∃ B, (A.restrictScalars ℝ).IsTestDensityTranspose B := fun ⟨B, hB⟩ ↦ hA' ⟨_, by
      simpa only [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] using hB.add (hC.smul (-1))⟩
    rw [LinearMap.extendCompactlySupportedBundleDistribution_eq_zero_of_not_exists hA,
      LinearMap.extendCompactlySupportedBundleDistribution_eq_zero_of_not_exists hA', sub_self]
    exact zero_mem _

/-- `A T` and `A' T` differ by a functional with empty wave front set. -/
private theorem waveFrontSet_extendCompactlySupportedBundleDistribution_sub_eq_empty
    (h : A - A' ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n)
      ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T -
        (A'.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) = ∅ := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  rw [← BundleTest.singularSupport_eq_empty_iff_waveFrontSet_eq_empty,
    ← BundleDistribution.mem_range_ofContMDiffSection_iff]
  exact extendCompactlySupportedBundleDistribution_sub_mem_range_ofContMDiffSection h T

/-- **The wave front set of `A T` depends only on `A` modulo locally smoothing operators.** If
`A, A' : Γ_c(E) → Γ(F)` are linear maps such that `A - A'` is locally smoothing, then
`WF(A T) = WF(A' T)` for every compactly supported distributional section `T` of `E`. -/
theorem waveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem
    (h : A - A' ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) =
      BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((A'.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) :=
  BundleTest.waveFrontSet_eq_of_waveFrontSet_sub_eq_empty
    (waveFrontSet_extendCompactlySupportedBundleDistribution_sub_eq_empty h T)

/-- **The `H^s` wave front set of `A T` depends only on `A` modulo locally smoothing operators.** If
`A, A' : Γ_c(E) → Γ(F)` are linear maps such that `A - A'` is locally smoothing, then
`WF_s(A T) = WF_s(A' T)` for every compactly supported distributional section `T` of `E` and every
real `s`. -/
theorem sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem
    (h : A - A' ∈ testSectionSmoothingPseudodifferentialOperators)
    (s : ℝ) (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) =
      BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
        ((A'.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) :=
  BundleTest.sobolevWaveFrontSet_eq_of_sobolevWaveFrontSet_sub_eq_empty <| subset_empty_iff.1 <|
    (BundleTest.sobolevWaveFrontSet_subset_waveFrontSet s _).trans
      (waveFrontSet_extendCompactlySupportedBundleDistribution_sub_eq_empty h T).subset

/-- **Microlocal elliptic regularity without proper support** (Hörmander III, §18.1). Let the
operator `A : Γ_c(E) → Γ(F)` differ from the properly supported classical pseudodifferential
operator `P` of order `m'` by a locally smoothing operator. Then
`WF(T) ⊆ WF(A T) ∪ Char(P) ∪ -Char(P)` for every compactly supported distributional section `T` of
`E`, where `-Char(P)` consists of the covectors `ξ` with `-ξ ∈ Char(P)`. -/
theorem waveFrontSet_subset_waveFrontSet_extendCompactlySupportedBundleDistribution_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hAP : A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n) T.val ⊆
      BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n)
          ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ∪
        sectionClassicalCharacteristicSet m' P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m' P} := by
  rw [waveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem hAP,
    extendCompactlySupportedBundleDistribution_comp_toSection hP]
  exact BundleTest.waveFrontSet_subset_waveFrontSet_extendBundleDistributionCLM_union hP T.val

/-- **Microlocal Sobolev elliptic regularity without proper support** (Hörmander III, §18.1). Let
the operator `A : Γ_c(E) → Γ(F)` differ from the properly supported classical pseudodifferential
operator `P` of order `m'` by a locally smoothing operator. Then
`WF_{s + m'}(T) ⊆ WF_s(A T) ∪ Char(P) ∪ -Char(P)` for every compactly supported distributional
section `T` of `E` and every real `s`. -/
theorem
    sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_union
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m')
    (hAP : A - P ∘ₗ BundleTest.toSection ℂ _ V E ∈ testSectionSmoothingPseudodifferentialOperators)
    (s : ℝ) (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m') T.val ⊆
      BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s
          ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ∪
        sectionClassicalCharacteristicSet m' P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m' P} := by
  rw [sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_eq_of_sub_mem hAP,
    extendCompactlySupportedBundleDistribution_comp_toSection hP]
  exact BundleTest.sobolevWaveFrontSet_subset_sobolevWaveFrontSet_extendBundleDistributionCLM_union
    hP s T.val

end Modulo

end TauCeti
