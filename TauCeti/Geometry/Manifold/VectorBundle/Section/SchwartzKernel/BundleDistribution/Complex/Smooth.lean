/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Support

/-!
# Smoothness of Schwartz kernels of complex bundles

Let `V → M` and `W → N` be smooth complex vector bundles. A complex Schwartz kernel `K`, a
distributional section of the complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N`, has a real
kernel `K_ℝ`, a distributional section of `V ⊠ Hom_ℝ(W, |Λ|_N)` with the same operator
(`TauCeti.BundleDistribution.realKernelCLM`).

The two determine each other by smooth bundle maps. For the quotient map
`q : V ⊠ Hom_ℝ(W, |Λ|_N) → V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`
(`TauCeti.DensityBundle.kernelCoeffToComplexCLM`) and its right inverse `σ`
(`TauCeti.DensityBundle.kernelCoeffOfComplexCLM`),

`K = ½ q K_ℝ` and `K_ℝ = 2 σ K`

(`TauCeti.BundleDistribution.eq_smul_mapCLM_realKernelCLM`,
`TauCeti.BundleDistribution.realKernelCLM_eq_smul_mapCLM`). Smooth bundle maps send smooth sections
to smooth sections, so the two kernels are smooth near the same points of `M × N`, and `K` is a
smooth section exactly when `K_ℝ` is. For the kernels of a continuous complex-linear map `B` from
the tests of `W` to the tests of `V`, this carries every description of `B` by the smoothness of its
real kernel (`ContinuousLinearMap.sectionSchwartzKernelDistribution`) over to the complex kernel
(`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex`).

## Main results

* `TauCeti.BundleDistribution.exists_notMem_dsupport_realKernelCLM_sub_ofSection_iff`: a complex
  kernel and its real kernel are smooth near the same points.
* `TauCeti.BundleDistribution.exists_realKernelCLM_eq_ofSection_iff`: one of them is the
  distributional section of a smooth section exactly when the other is.
* `exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff` and
  `exists_sectionSchwartzKernelDistributionComplex_eq_ofSection_iff`, in `ContinuousLinearMap`: the
  same for the two kernels of a complex-linear map between bundle tests.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed.,
  Springer, 1990, §5.2 (the Schwartz kernel theorem) and §6.3 (distributions on manifolds and
  sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest TauCeti.BundleDistribution

namespace TauCeti.BundleDistribution

/-- If a distributional section `T` agrees near `x` with a smooth section, then so does `a (A T)`,
for a smooth bundle map `A` and a real number `a`. -/
private theorem exists_notMem_dsupport_smul_mapCLM_sub_ofSection
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {A : ∀ x, V x →L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
    (a : ℝ) {T : BundleDistribution I M F V} {x : M}
    (hT : ∃ u : Cₛ^∞⟮I; F, V⟯, x ∉ dsupport ⇑(T - ofSection I F u)) :
    ∃ w : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(a • mapCLM hA T - ofSection I G w) := by
  obtain ⟨u, hu⟩ := hT
  refine ⟨a • ⟨_, hA.clm_bundle_apply u.contMDiff⟩, fun h ↦
    notMem_dsupport_mapCLM_sub_ofSection hA
      (u.contMDiff.continuous.locallyIntegrableSection I) hu ?_⟩
  rw [ContMDiffSection.coe_smul, ofSection_smul, ← smul_sub, FunLike.coe_smul] at h
  exact dsupport_smul_subset a _ h

end TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "KerB" => KernelCoeff J V W
local notation "KerC" => KernelCoeffComplex J V W
local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "PKC" => ProjectiveTensor ℂ F (ComplexDualModel G)

variable [MeasurableSpace E'] [BorelSpace E']

namespace TauCeti.BundleDistribution

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- **A complex kernel and its real kernel are smooth near the same points.** The real kernel of `K`
agrees near `p` with the distributional section of a smooth section of `V ⊠ Hom_ℝ(W, |Λ|_N)` exactly
when `K` agrees near `p` with that of a smooth section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`. -/
theorem exists_notMem_dsupport_realKernelCLM_sub_ofSection_iff
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} {p : M × N} :
    (∃ k : Cₛ^∞⟮I.prod J; PK, KerB⟯, p ∉ dsupport
      ⇑(realKernelCLM I J F V G W K - ofSection (I.prod J) PK k)) ↔
    ∃ k : Cₛ^∞⟮I.prod J; PKC, KerC⟯, p ∉ dsupport ⇑(K - ofSection (I.prod J) PKC k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_smul_mapCLM_realKernelCLM K]
    exact exists_notMem_dsupport_smul_mapCLM_sub_ofSection _ _ h
  · rw [realKernelCLM_eq_smul_mapCLM]
    exact exists_notMem_dsupport_smul_mapCLM_sub_ofSection _ _ h

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- **A complex kernel is smooth exactly when its real kernel is.** The real kernel of `K` is the
distributional section of a smooth section of `V ⊠ Hom_ℝ(W, |Λ|_N)` exactly when `K` is that of a
smooth section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`. -/
theorem exists_realKernelCLM_eq_ofSection_iff
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} :
    (∃ k : Cₛ^∞⟮I.prod J; PK, KerB⟯,
      realKernelCLM I J F V G W K = ofSection (I.prod J) PK k) ↔
    ∃ k : Cₛ^∞⟮I.prod J; PKC, KerC⟯, K = ofSection (I.prod J) PKC k := by
  simp only [exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub,
    exists_notMem_dsupport_realKernelCLM_sub_ofSection_iff]

end TauCeti.BundleDistribution

namespace ContinuousLinearMap

/-- **The complex and the real Schwartz kernel are smooth near the same points.** The complex
Schwartz kernel of `B` agrees near `p` with the distributional section of a smooth section of
`V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` exactly when the kernel of `B` as a real-linear map agrees near `p` with
that of a smooth section of `V ⊠ Hom_ℝ(W, |Λ|_N)`. -/
theorem exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff
    {B : BundleTest J G W →L[ℂ] BundleTest I F V} {p : M × N} :
    (∃ k : Cₛ^∞⟮I.prod J; PKC, KerC⟯, p ∉ dsupport
      ⇑(B.sectionSchwartzKernelDistributionComplex - ofSection (I.prod J) PKC k)) ↔
    ∃ k : Cₛ^∞⟮I.prod J; PK, KerB⟯, p ∉ dsupport
      ⇑((B.restrictScalars ℝ).sectionSchwartzKernelDistribution - ofSection (I.prod J) PK k) := by
  rw [← realKernelCLM_sectionSchwartzKernelDistributionComplex,
    exists_notMem_dsupport_realKernelCLM_sub_ofSection_iff]

/-- **The complex Schwartz kernel is smooth exactly when the real one is.** The complex Schwartz
kernel of `B` is the distributional section of a smooth section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` exactly
when the kernel of `B` as a real-linear map is that of a smooth section of
`V ⊠ Hom_ℝ(W, |Λ|_N)`. -/
theorem exists_sectionSchwartzKernelDistributionComplex_eq_ofSection_iff
    {B : BundleTest J G W →L[ℂ] BundleTest I F V} :
    (∃ k : Cₛ^∞⟮I.prod J; PKC, KerC⟯,
      B.sectionSchwartzKernelDistributionComplex = ofSection (I.prod J) PKC k) ↔
    ∃ k : Cₛ^∞⟮I.prod J; PK, KerB⟯,
      (B.restrictScalars ℝ).sectionSchwartzKernelDistribution = ofSection (I.prod J) PK k := by
  rw [← realKernelCLM_sectionSchwartzKernelDistributionComplex,
    exists_realKernelCLM_eq_ofSection_iff]

end ContinuousLinearMap
