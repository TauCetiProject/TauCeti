/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Atlas
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel.Complex
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Smooth

/-!
# Pseudodifferential operators between complex bundles through their complex Schwartz kernels

Let `M` be a σ-compact manifold of positive dimension modelled on `ℝⁿ`, and `E`, `F` smooth complex
vector bundles of finite rank over `M`. A classical pseudodifferential operator `P : Γ(E) → Γ(F)`
has a complex Schwartz kernel `K_P`, a distributional section of the complex bundle
`F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)` over `M × M`
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex`). It is smooth near the
same points as the kernel of the underlying real-linear operator
(`exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff`, in
`ContinuousLinearMap`). So the classical description of pseudodifferential operators by their
kernels holds for `K_P`:

* `K_P` is smooth off the diagonal;
* the operators of order `-∞` are the properly supported operators with smooth kernel;
* the classical operators of order `m` are the properly supported operators whose kernel is smooth
  off the diagonal and whose compressions in one covering family of trivializing charts are
  quantizations of classical symbols of order `m`.

## Main results

* `exists_sectionPseudodifferentialKernelDistributionComplex_eq_ofSection`, in
  `TauCeti.BundleTest`: the kernel of an operator of order `-∞` is smooth.
* `exists_notMem_dsupport_sectionPseudodifferentialKernelDistributionComplex_sub`, in
  `TauCeti.BundleTest`: the kernel is smooth off the diagonal.
* `mem_sectionSmoothingPseudodifferentialOperators_iff_sectionSchwartzKernelDistributionComplex`, in
  `TauCeti`: order `-∞` is smoothness of the kernel.
* `mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_notMem_dsupport_complexKernel`,
  in `TauCeti`: the classical class through the complex kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (Definition 18.1.20, pseudolocality, and operators of order `-∞` as those with smooth kernels).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.1 (the classical class
  through a kernel smooth off the diagonal and chart compressions in one covering family).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped ContDiff Manifold Distributions SchwartzMap CompactConvergenceCLM

namespace TauCeti

open BundleTest BundleDistribution
open ContinuousLinearMap
  (exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "I₀₂" => ModelWithCorners.prod 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
local notation "PKC" => ProjectiveTensor ℂ W (DensityBundle.ComplexDualModel V)

-- The smooth sections of `F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)`, the coefficient bundle of the Schwartz kernels of
-- complex-linear operators from sections of `E` to sections of `F`.
local notation "KernelSection" => Cₛ^∞⟮I₀₂; PKC, DensityBundle.KernelCoeffComplex I₀ F E⟯

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

namespace BundleTest

/-- **The complex kernel of an operator of order `-∞` is smooth**: on a manifold of positive
dimension, it is the distributional section of a smooth section of `F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)`. -/
theorem exists_sectionPseudodifferentialKernelDistributionComplex_eq_ofSection [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ k : KernelSection,
      sectionPseudodifferentialKernelDistributionComplex hP = ofSection I₀₂ PKC k := by
  rw [← exists_realKernelCLM_eq_ofSection_iff,
    realKernelCLM_sectionPseudodifferentialKernelDistributionComplex]
  exact exists_sectionPseudodifferentialKernelDistribution_eq_ofSection hP hP'

/-- **The complex kernel of a pseudodifferential operator is smooth off the diagonal.** On a
manifold of positive dimension, for `x ≠ y`, the complex kernel of a classical pseudodifferential
operator agrees near `(x, y)` with the distributional section of a smooth section `k` of
`F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)`. -/
theorem exists_notMem_dsupport_sectionPseudodifferentialKernelDistributionComplex_sub [NeZero n]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ k : KernelSection, (x, y) ∉ dsupport
      ⇑(sectionPseudodifferentialKernelDistributionComplex hP - ofSection I₀₂ PKC k) := by
  rw [← exists_notMem_dsupport_realKernelCLM_sub_ofSection_iff,
    realKernelCLM_sectionPseudodifferentialKernelDistributionComplex]
  exact exists_notMem_dsupport_sectionPseudodifferentialKernelDistribution_sub hP hxy

end BundleTest

/-- **Order `-∞` is smoothness of the complex Schwartz kernel.** Let `P : Γ(E) → Γ(F)` act on
compactly supported sections as the continuous complex-linear map `A` of bundle tests. On a manifold
of positive dimension, `P` has order `-∞` exactly when it is properly supported and its complex
Schwartz kernel is the distributional section of a smooth section of
`F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)`. -/
theorem
    mem_sectionSmoothingPseudodifferentialOperators_iff_sectionSchwartzKernelDistributionComplex
    [NeZero n] {A : BundleTest I₀ V E →L[ℂ] BundleTest I₀ W F}
    (hA : ∀ (s : BundleTest I₀ V E) (x : M),
      A s x = P ((ofCompactlySupported I₀ V E).symm s).val x) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∃ k : KernelSection,
        A.sectionSchwartzKernelDistributionComplex = ofSection I₀₂ PKC k := by
  rw [ContinuousLinearMap.exists_sectionSchwartzKernelDistributionComplex_eq_ofSection_iff]
  exact mem_sectionSmoothingPseudodifferentialOperators_iff_sectionSchwartzKernelDistribution
    (A := A.restrictScalars ℝ) hA

/-- **Classical pseudodifferential operators through their complex Schwartz kernels.** Let `eᵢ` be
charts of the maximal atlas of a manifold of positive dimension whose sources cover `M`, the source
of each `eᵢ` lying in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. An operator
`P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` exactly when

* it is properly supported;
* it acts on compactly supported sections as a continuous complex-linear map `A` of bundle tests
  whose complex Schwartz kernel, a distributional section of `F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)` over `M × M`,
  is smooth off the diagonal: near every `(x, y)` with `x ≠ y` it agrees with a smooth section `k`;
* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the chart compression
  `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical symbol of
  order `m` with values in `V →L[ℂ] W`. -/
theorem
    mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_notMem_dsupport_complexKernel
    [NeZero n] {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔ IsSectionProperlySupported P ∧
      (∃ A : BundleTest I₀ V E →L[ℂ] BundleTest I₀ W F,
        (∀ s x, A s x = P ((ofCompactlySupported I₀ V E).symm s).val x) ∧
        ∀ x y : M, x ≠ y → ∃ k : KernelSection, (x, y) ∉ dsupport
          ⇑(A.sectionSchwartzKernelDistributionComplex - ofSection I₀₂ PKC k)) ∧
      ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y =
            φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
              (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y)) := by
  have hreal := mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_notMem_dsupport
    (P := P) (m := m) he hE hF hcover
  refine ⟨fun hP ↦ ⟨(hreal.1 hP).1, ⟨sectionPseudodifferentialComplexCLM P hP,
    sectionPseudodifferentialComplexCLM_apply hP, fun x y hxy ↦ ?_⟩, (hreal.1 hP).2.2⟩, ?_⟩
  · rw [←
    sectionPseudodifferentialKernelDistributionComplex_eq_sectionSchwartzKernelDistributionComplex]
    exact exists_notMem_dsupport_sectionPseudodifferentialKernelDistributionComplex_sub hP hxy
  · rintro ⟨hP, ⟨A, hA, hoff⟩, hchart⟩
    exact hreal.2 ⟨hP, ⟨A.restrictScalars ℝ, hA, fun x y hxy ↦
      exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff.1
        (hoff x y hxy)⟩, hchart⟩

end TauCeti
