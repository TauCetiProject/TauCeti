/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WaveFrontSet.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.TestTranspose.Composition
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Pseudodifferential operators without proper support on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `A : Γ_c(E) → Γ(F)` be a classical
pseudodifferential operator of order `m`, not necessarily properly supported
(`TauCeti.testSectionClassicalPseudodifferentialOperators`). This file extends `A` by transposition
to the distributional sections `T` of `E` with compact support
(`TauCeti.BundleDistribution.compactlySupported`). The compact support of `T` replaces the proper
support of `A`: the density transpose `Aᵗ φ` of a test `φ` is a smooth section of `Hom(E, |Λ|)`,
in general without compact support, and `(A T) φ = T (g Aᵗ φ)` for any smooth cutoff `g` equal to
`1` near the support of `T`.

The extension is `LinearMap.extendCompactlySupportedBundleDistribution`, defined for every linear
map from bundle tests to smooth sections and applied here to the real-linear map underlying `A`. It
extends `A` when `A` has a density transpose, which is the first result here
(`TauCeti.exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators`).
For a test `φ` and a compact set `L`, take smooth functions `f` and `g` with compact support, equal
to `1` near the support of `φ` and near `L`. The compression `s ↦ f A (g s)` is a properly supported
operator, and its density transpose at `φ` represents `t ↦ ∫ φ (A t)` on the tests supported in `L`.
These local transposes glue (`LinearMap.exists_isTestDensityTranspose`).

The same compressions compute the extension locally: `f (A T) = (f A g) T` when `g = 1` near the
support of `T`
(`TauCeti.smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq`). So local statements about
the action of properly supported operators on distributional sections hold for `A`.

## Main results

* `TauCeti.exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators`:
  `A` has a density transpose.
* `TauCeti.extendCompactlySupportedBundleDistribution_ofSection_of_mem`: the action on compactly
  supported distributional sections extends `A`.
* `TauCeti.extendCompactlySupportedBundleDistribution_comp_toSection`: for a properly supported
  operator it is the action by the density transpose on bundle tests.
* `TauCeti.extendCompactlySupportedBundleDistribution_comp_left`,
  `TauCeti.extendCompactlySupportedBundleDistribution_comp_testLinearMap`: `(Q A) T = Q (A T)` and
  `(A Q) T = A (Q T)` for `Q` properly supported.
* `TauCeti.waveFrontSet_extendCompactlySupportedBundleDistribution_subset`,
  `TauCeti.sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_subset`:
  `WF(A T) ⊆ WF(T)` and `WF_{s - m}(A T) ⊆ WF_s(T)`, with the corresponding inclusions of singular
  supports.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (kernels and compactly supported distributions) and §6.3 (operators between
  sections of vector bundles).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators on manifolds, their action on distributions with compact support,
  and the wave front set of `A u`).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I.
-/

public section

noncomputable section

open Bundle Filter Set Topology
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

/-! ### The density transpose and the extension -/

/-- **Pseudodifferential operators without proper support have density transposes.** For a classical
pseudodifferential operator `A : Γ_c(E) → Γ(F)`, not necessarily properly supported, there is a
linear map `B` from the dual-density tests of `F` to the smooth sections of `Hom(E, |Λ|)` with
`∫ (B φ) (t) = ∫ φ (A t)` for every test `t` of `E`. The sections `B φ` need not have compact
support. -/
theorem exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) :
    ∃ B, (A.restrictScalars ℝ).IsTestDensityTranspose B := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine LinearMap.exists_isTestDensityTranspose fun φ L hL ↦ ?_
  obtain ⟨f, hf, hf1⟩ := φ.isCompact_tsupport.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hg, hg1⟩ := hL.exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  -- `σ = (f A g)ᵗ φ` represents `t ↦ ∫ φ (A t)` on the tests supported in `L`.
  refine ⟨((BundleTest.ofCompactlySupported _ _ _).symm ((BundleTest.sectionPseudodifferentialCLM _
    (mem_testSectionClassicalPseudodifferentialOperators_iff.1 hA f g hf hg)).densityTranspose
      φ)).val, fun t ht ↦ ?_⟩
  rw [BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply]
  refine congrArg integralDensity (funext fun x ↦ ?_)
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [BundleTest.sectionPseudodifferentialCLM_apply, smul_comp_cutoff_apply,
      hf1.self_of_nhdsSet x (subset_closure hx), one_smul, ← BundleTest.toSection_eq_val (𝕜 := ℂ) t,
      BundleTest.cutoff_toSection_eq_self hg fun y hy ↦ hg1.self_of_nhdsSet y
        (ht (subset_closure hy)), LinearMap.restrictScalars_apply]

/-- **Pseudodifferential operators without proper support extend to compactly supported
distributional sections.** The action of a classical pseudodifferential operator
`A : Γ_c(E) → Γ(F)` on the compactly supported distributional sections of `E`
(`LinearMap.extendCompactlySupportedBundleDistribution`) sends the distributional section of a
test `t` to that of the smooth section `A t`. -/
theorem extendCompactlySupportedBundleDistribution_ofSection_of_mem
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    (t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :
    (A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution
        ⟨BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑t),
          BundleDistribution.ofSection_mem_compactlySupported t.isCompact_tsupport⟩ =
      BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(A t)) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  LinearMap.extendCompactlySupportedBundleDistribution_ofSection
    (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators hA) t

/-- **The action is locally that of properly supported operators.** Let `f` and `g` be smooth
functions with compact support, with `g = 1` near the support of the distributional section `T` of
`E`. Then `f (A T)` is the image of `T` under the compression `s ↦ f A (g s)`, a properly supported
classical pseudodifferential operator of the order of `A`. -/
theorem smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E)
    (hg1 : ∀ᶠ x in 𝓝ˢ (BundleTest.dsupport T.val), g x = 1) :
    BundleTest.smulLeftDualCLM f
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) =
      (BundleTest.sectionPseudodifferentialCLM _
        (mem_testSectionClassicalPseudodifferentialOperators_iff.1 hA (ContMDiffMap.ofReal f)
          (ContMDiffMap.ofReal g) (ContMDiffMap.hasCompactSupport_ofReal.2 hf)
          (ContMDiffMap.hasCompactSupport_ofReal.2 hg))).extendBundleDistributionCLM T.val := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine LinearMap.smulLeftDualCLM_extendCompactlySupportedBundleDistribution
    (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators hA)
    ⟨_, BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM _⟩ hg
    (fun t x ↦ ?_) T hg1
  -- The cutoff of `t` by `g` is the test `g t`.
  have ht : BundleTest.cutoff V E (ContMDiffMap.ofReal g)
      (ContMDiffMap.hasCompactSupport_ofReal.2 hg)
      ((BundleTest.ofCompactlySupported 𝓘(ℝ, CoordinateSpace n) V E).symm t).val =
        BundleTest.smulLeftCLM g t :=
    BundleTest.ext fun y ↦ by simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [BundleTest.sectionPseudodifferentialCLM_apply, smul_comp_cutoff_apply,
    ContMDiffMap.ofReal_apply, LinearMap.restrictScalars_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), ht, RCLike.ofReal_eq_complex_ofReal]

/-- **Agreement with the action of properly supported operators.** For a properly supported
classical pseudodifferential operator `P : Γ(E) → Γ(F)`, the action on compactly supported
distributional sections of its restriction to bundle tests is the action of `P` on all
distributional sections, `T ↦ T ∘ Pᵗ` (`ContinuousLinearMap.extendBundleDistributionCLM`). -/
theorem extendCompactlySupportedBundleDistribution_comp_toSection
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    ((P ∘ₗ BundleTest.toSection ℂ _ V E).restrictScalars
        ℝ).extendCompactlySupportedBundleDistribution T =
      (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T.val :=
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  LinearMap.extendCompactlySupportedBundleDistribution_eq_extendBundleDistributionCLM
    ⟨_, BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩
    (fun t x ↦ by
      rw [BundleTest.sectionPseudodifferentialCLM_apply, LinearMap.restrictScalars_apply,
        LinearMap.comp_apply, BundleTest.toSection_eq_val]) T

/-! ### Composition with properly supported operators -/

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [∀ x, TopologicalSpace (G x)] [∀ x, IsTopologicalAddGroup (G x)]
  [∀ x, ContinuousSMul ℝ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] {m' : ℝ}

/-- **Composition with a properly supported operator on the left.** Let `Q : Γ(F) → Γ(G)` be a
properly supported classical pseudodifferential operator. Then `(Q ∘ A) T = Q (A T)` for every
compactly supported distributional section `T` of `E`. The distributional section `A T` need not
have compact support, but `Q` acts on all distributional sections. -/
theorem extendCompactlySupportedBundleDistribution_comp_left
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    ((Q ∘ₗ A).restrictScalars ℝ).extendCompactlySupportedBundleDistribution T =
      (BundleTest.sectionPseudodifferentialCLM Q hQ).extendBundleDistributionCLM
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  LinearMap.extendCompactlySupportedBundleDistribution_comp_left
    (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators hA)
    (Q := Q.restrictScalars ℝ)
    (BundleTest.integralDensity_densityTranspose_sectionPseudodifferentialCLM_apply_section hQ) T

/-- **Composition with a properly supported operator on the right.** Let `P : Γ(E) → Γ(F)` be a
properly supported classical pseudodifferential operator, and let `B : Γ_c(F) → Γ(G)` be a classical
pseudodifferential operator which need not be properly supported. Then `(B ∘ P) T = B (P T)` for
every compactly supported distributional section `T` of `E`, for which `P T` has compact
support. -/
theorem extendCompactlySupportedBundleDistribution_comp_testLinearMap
    {B : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hB : B ∈ testSectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    ((B ∘ₗ (mem_sectionClassicalPseudodifferentialOperators_iff.1
        hP).1.testLinearMap).restrictScalars ℝ).extendCompactlySupportedBundleDistribution T =
      (B.restrictScalars ℝ).extendCompactlySupportedBundleDistribution
        ⟨(BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T.val,
          BundleTest.mem_compactlySupportedDual.2 <|
            BundleTest.isCompact_dsupport_extendBundleDistributionCLM_sectionPseudodifferentialCLM
              hP (BundleTest.mem_compactlySupportedDual.1 T.property)⟩ := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hBP : (B ∘ₗ (mem_sectionClassicalPseudodifferentialOperators_iff.1
      hP).1.testLinearMap).restrictScalars ℝ = B.restrictScalars ℝ ∘ₗ
        (BundleTest.sectionPseudodifferentialCLM P hP).toLinearMap :=
    LinearMap.ext fun t ↦
      congrArg B (BundleTest.sectionPseudodifferentialCLM_eq_testLinearMap hP t).symm
  rw [hBP]
  exact LinearMap.extendCompactlySupportedBundleDistribution_comp_right
    (exists_isTestDensityTranspose_of_mem_testSectionClassicalPseudodifferentialOperators hB)
    ⟨_, BundleTest.isDensityTranspose_densityTranspose_sectionPseudodifferentialCLM hP⟩
    (fun _ ↦ BundleTest.exists_isCompact_forall_tsupport_sectionPseudodifferentialCLM_subset hP) T

end Comp

/-! ### Microlocality -/

/-- Near each point `x` the distributional section `A T` is the image of `T` under a properly
supported operator of the order of `A`: this holds after multiplication by a smooth function which
does not vanish at `x`. -/
private theorem exists_smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) (x : M) :
    ∃ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯, f x ≠ 0 ∧
      ∃ (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hP : P ∈ sectionClassicalPseudodifferentialOperators m),
        BundleTest.smulLeftDualCLM f
            ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) =
          (BundleTest.sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM T.val := by
  obtain ⟨f, hf, hf1⟩ := (isCompact_singleton (x :=
    x)).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hg, hg1⟩ := (BundleTest.mem_compactlySupportedDual.1
    T.property).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  exact ⟨f, by simp [hf1.self_of_nhdsSet x rfl], _, _,
    smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq hA hf hg T hg1⟩

/-- **Microlocality without proper support.** The wave front set of the image `A T` of a compactly
supported distributional section `T` of `E` under a classical pseudodifferential operator
`A : Γ_c(E) → Γ(F)`, not necessarily properly supported, lies in the wave front set of `T`. -/
theorem waveFrontSet_extendCompactlySupportedBundleDistribution_subset
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n)
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ⊆
      BundleTest.waveFrontSet 𝓘(ℝ, CoordinateSpace n) T.val := by
  intro p hp
  obtain ⟨f, hf, P, hP, hfP⟩ :=
    exists_smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq hA T p.proj
  rw [← BundleTest.mem_waveFrontSet_smulLeftDualCLM_iff hf, hfP] at hp
  exact BundleTest.waveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
    hP _ hp

/-- **The order shift of the `H^s` wave front set without proper support.** For a classical
pseudodifferential operator `A : Γ_c(E) → Γ(F)` of order `m`, not necessarily properly supported,
and a compactly supported distributional section `T` of `E`, `WF_{s - m}(A T) ⊆ WF_s(T)`. -/
theorem sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_subset
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ⊆
      BundleTest.sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T.val := by
  intro p hp
  obtain ⟨f, hf, P, hP, hfP⟩ :=
    exists_smulLeftDualCLM_extendCompactlySupportedBundleDistribution_eq hA T p.proj
  rw [← BundleTest.mem_sobolevWaveFrontSet_smulLeftDualCLM_iff hf, hfP] at hp
  exact
    BundleTest.sobolevWaveFrontSet_extendBundleDistributionCLM_sectionPseudodifferentialCLM_subset
      hP s _ hp

/-- **Pseudolocality without proper support.** The singular support of `A T` lies in that of the
compactly supported distributional section `T`. In particular `A T` is smooth off the support of
`T`. -/
theorem singularSupport_extendCompactlySupportedBundleDistribution_subset
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n)
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ⊆
      BundleTest.singularSupport 𝓘(ℝ, CoordinateSpace n) T.val := by
  rw [← BundleTest.proj_image_waveFrontSet, ← BundleTest.proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_extendCompactlySupportedBundleDistribution_subset hA T)

/-- **The order shift of the `H^s` singular support without proper support.** For `A` of order `m`,
the distributional section `A T` is `H^{s - m}` near every point near which `T` is `H^s`. -/
theorem sobolevSingularSupport_extendCompactlySupportedBundleDistribution_subset
    (hA : A ∈ testSectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E) :
    BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) (s - m)
        ((A.restrictScalars ℝ).extendCompactlySupportedBundleDistribution T) ⊆
      BundleTest.sobolevSingularSupport 𝓘(ℝ, CoordinateSpace n) s T.val := by
  rw [← BundleTest.proj_image_sobolevWaveFrontSet, ← BundleTest.proj_image_sobolevWaveFrontSet]
  exact image_mono (sobolevWaveFrontSet_extendCompactlySupportedBundleDistribution_subset hA s T)

end TauCeti
