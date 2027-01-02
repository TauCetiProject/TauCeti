/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Gluing

/-!
# Smoothness of Schwartz kernels of complex-linear operators

Let `V → M` and `W → N` be smooth complex vector bundles and `B` a continuous complex-linear map
from the tests of `W` to the tests of `V`. It has two Schwartz kernels over `M × N`: the kernel
`K_ℝ` of `B` as a real-linear map, a distributional section of `V ⊠ Hom_ℝ(W, |Λ|_N)`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`), and the kernel `K_ℂ` of `B` as a
complex-linear map, a distributional section of the complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`
(`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex`).

The two determine each other by smooth bundle maps. For the quotient map
`q : V ⊠ Hom_ℝ(W, |Λ|_N) → V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`
(`TauCeti.DensityBundle.kernelCoeffToComplexCLM`) and its right inverse `σ`
(`TauCeti.DensityBundle.kernelCoeffOfComplexCLM`),

`K_ℂ = ½ q K_ℝ` and `K_ℝ = 2 σ K_ℂ`.

The second identity uses that `B` is complex-linear: the image of `σ` consists of the kernels of
complex-linear maps. Smooth bundle maps send smooth sections to smooth sections, so the two kernels
are smooth near the same points of `M × N`, and `K_ℂ` is a smooth section exactly when `K_ℝ` is.
This carries every description of an operator by the smoothness of its real kernel over to the
complex kernel.

## Main results

* `ContinuousLinearMap.sectionSchwartzKernelDistribution_restrictScalars_apply`: the real kernel in
  terms of the complex one, the converse of
  `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_apply`.
* `exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff`, in
  `ContinuousLinearMap`: the two kernels are smooth near the same points.
* `ContinuousLinearMap.exists_sectionSchwartzKernelDistributionComplex_eq_ofSection_iff`: one kernel
  is the distributional section of a smooth section exactly when the other is.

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

namespace ContinuousLinearMap

/-- Let `S = a (T ∘ L)`, where `L` is the precomposition of dual-density tests with a smooth bundle
map `A`. If `T` agrees near `x` with a smooth section, then so does `S`. -/
private theorem exists_notMem_dsupport_sub_ofSection_of_comp
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {A : ∀ x, V x →L[ℝ] W x}
    (hA : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun q : TotalSpace F V ↦ TotalSpace.mk' G (E := W) q.proj (A q.proj q.snd)))
    {L : DualDensityTest I M G W →L[ℝ] DualDensityTest I M F V}
    (hL : ∀ τ x, L τ x = (τ x).comp (A x)) {T : BundleDistribution I M F V}
    {S : BundleDistribution I M G W} (a : ℝ) (hS : ∀ τ, S τ = a * T (L τ)) {x : M}
    {u : Cₛ^∞⟮I; F, V⟯} (hx : x ∉ dsupport ⇑(T - ofSection I F u)) :
    ∃ w : Cₛ^∞⟮I; G, W⟯, x ∉ dsupport ⇑(S - ofSection I G w) := by
  have hA' := (contMDiff_hom_bundle_iff A).2 hA
  have hST : S = a • BundleDistribution.mapCLM hA' T := by
    ext τ
    rw [hS, _root_.smul_apply, BundleDistribution.mapCLM_apply, smul_eq_mul,
      show L τ = precompCLM hA' τ from BundleTest.ext fun y ↦ by rw [hL, precompCLM_apply]]
  refine ⟨a • ⟨_, hA'.clm_bundle_apply u.contMDiff⟩, fun h ↦
    notMem_dsupport_mapCLM_sub_ofSection hA'
      (u.contMDiff.continuous.locallyIntegrableSection I) hx ?_⟩
  rw [hST, ContMDiffSection.coe_smul, ofSection_smul, ← smul_sub, FunLike.coe_smul] at h
  exact dsupport_smul_subset a _ h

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

/-- The real Schwartz kernel of a complex-linear map `B`, on a test `τ` of the real coefficient
bundle, is twice the complex Schwartz kernel of `B` on the image of `τ` in the tests of the complex
coefficient bundle (`TauCeti.BundleTest.toKernelCoeffComplexCLM`). -/
theorem sectionSchwartzKernelDistribution_restrictScalars_apply
    (B : BundleTest J G W →L[ℂ] BundleTest I F V) (τ : DualDensityTest (I.prod J) (M × N) PK KerB) :
    (B.restrictScalars ℝ).sectionSchwartzKernelDistribution τ =
      2 * B.sectionSchwartzKernelDistributionComplex (toKernelCoeffComplexCLM I J F V G W τ) := by
  have h : (2 : ℝ) • (toKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ
      B.sectionSchwartzKernelDistributionComplex =
        (B.restrictScalars ℝ).sectionSchwartzKernelDistribution := by
    refine eq_sectionSchwartzKernelDistribution_iff.2 fun φ t ↦ ?_
    rw [_root_.smul_apply, precompCompactConvergenceCLM_apply_apply, ← map_smul,
      ← dualDensityProdComplex_eq_smul,
      sectionSchwartzKernelDistributionComplex_dualDensityProdComplex, coe_restrictScalars']
  rw [← h, _root_.smul_apply, precompCompactConvergenceCLM_apply_apply, smul_eq_mul]

variable [MeasurableSpace E'] [BorelSpace E']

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
  constructor
  · rintro ⟨k, hk⟩
    exact exists_notMem_dsupport_sub_ofSection_of_comp (V := KerC) (W := KerB)
      (A := kernelCoeffOfComplexCLM J V W)
      (contMDiff_kernelCoeffOfComplexCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W))
      (L := toKernelCoeffComplexCLM I J F V G W) toKernelCoeffComplexCLM_apply 2
      (sectionSchwartzKernelDistribution_restrictScalars_apply B) hk
  · rintro ⟨k, hk⟩
    exact exists_notMem_dsupport_sub_ofSection_of_comp (V := KerB) (W := KerC)
      (A := kernelCoeffToComplexCLM J V W)
      (contMDiff_kernelCoeffToComplexCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W))
      (L := ofKernelCoeffComplexCLM I J F V G W) ofKernelCoeffComplexCLM_apply 2⁻¹
      (sectionSchwartzKernelDistributionComplex_apply B) hk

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
  simp only [exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub,
    exists_notMem_dsupport_sectionSchwartzKernelDistributionComplex_sub_ofSection_iff]

end ContinuousLinearMap
