/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DistributionTranspose

/-!
# The support of the transposed kernel with values in densities

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. The transposed kernel `Kᵗ` (`TauCeti.BundleDistribution.transposeKernel`) of
a distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N` is a distributional section of
`Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`. This file shows that `(y, x)` lies in
the support of `Kᵗ` exactly when `(x, y)` lies in that of `K`
(`TauCeti.BundleDistribution.dsupport_transposeKernel`).

## Implementation notes

Instance search runs out of budget on the bundle structures of the external tensor products of
double dual-density bundles that occur here, `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` and
`Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)`. Their topologies and fibre, vector and smooth
vector bundle structures are therefore registered as instances scoped to the namespace
`TauCeti.BundleDistribution`, given by the tensor-product constructions
`Bundle.TensorProduct.topologicalSpaceTotalSpace`, `Bundle.TensorProduct.fiberBundle`,
`Bundle.TensorProduct.vectorBundle` and `ContMDiffVectorBundle.tensorProduct` that instance search
finds for external tensor products of bundles in general. For the transposed coefficient bundle
`TauCeti.DensityBundle.KernelCoeff I DW DV` these are
`TauCeti.BundleDistribution.topologicalSpaceTransposeKernelCoeff`,
`TauCeti.BundleDistribution.fiberBundleTransposeKernelCoeff`,
`TauCeti.BundleDistribution.vectorBundleTransposeKernelCoeff` and
`TauCeti.BundleDistribution.contMDiffVectorBundleTransposeKernelCoeff`; for
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` they are
`TauCeti.BundleDistribution.topologicalSpaceDoubleDualExternalTensor`,
`TauCeti.BundleDistribution.fiberBundleDoubleDualExternalTensor`,
`TauCeti.BundleDistribution.vectorBundleDoubleDualExternalTensor` and
`TauCeti.BundleDistribution.contMDiffVectorBundleDoubleDualExternalTensor`. Statements about the
support of the transposed kernel outside this namespace need
`open scoped TauCeti.BundleDistribution`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose and the support of the kernel) and §6.3
  (kernels of operators between sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "PKᵗ" => ProjectiveTensor ℝ (G →L[ℝ] ℝ) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
local notation "PSᵗ" => ProjectiveTensor ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ) (F →L[ℝ] ℝ)
local notation "DV" => fun x : M ↦ V x →L[ℝ] DensityBundle I M x
local notation "DW" => fun y : N ↦ W y →L[ℝ] DensityBundle J N y
local notation "DDV" => fun x : M ↦ (V x →L[ℝ] DensityBundle I M x) →L[ℝ] DensityBundle I M x
local notation "DDW" => fun y : N ↦ (W y →L[ℝ] DensityBundle J N y) →L[ℝ] DensityBundle J N y

namespace TauCeti.BundleDistribution

/-! ### Bundle structures of the transposed coefficient bundles -/

/-- The total-space topology of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`. -/
scoped instance topologicalSpaceTransposeKernelCoeff :
    TopologicalSpace (TotalSpace PKᵗ (KernelCoeff I DW DV)) :=
  Bundle.TensorProduct.topologicalSpaceTotalSpace ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The fibre bundle structure of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`. -/
scoped instance fiberBundleTransposeKernelCoeff : FiberBundle PKᵗ (KernelCoeff I DW DV) :=
  Bundle.TensorProduct.fiberBundle ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The vector bundle structure of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`. -/
scoped instance vectorBundleTransposeKernelCoeff : VectorBundle ℝ PKᵗ (KernelCoeff I DW DV) :=
  Bundle.TensorProduct.vectorBundle ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` is a smooth vector bundle over `N × M`. -/
scoped instance contMDiffVectorBundleTransposeKernelCoeff :
    ContMDiffVectorBundle ∞ PKᵗ (KernelCoeff I DW DV) (J.prod I) :=
  ContMDiffVectorBundle.tensorProduct (𝕜 := ℝ) (F₁ := G →L[ℝ] ℝ)
    (E₁ := (ContinuousMap.fst : C(N × M, N)) *ᵖ DW) (F₂ := (F →L[ℝ] ℝ) →L[ℝ] ℝ)
    (E₂ := (ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The total-space topology of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`. -/
scoped instance topologicalSpaceDoubleDualExternalTensor :
    TopologicalSpace (TotalSpace PSᵗ (ExternalTensor ℝ DDW DV)) :=
  Bundle.TensorProduct.topologicalSpaceTotalSpace ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- The fibre bundle structure of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`. -/
scoped instance fiberBundleDoubleDualExternalTensor :
    FiberBundle PSᵗ (ExternalTensor ℝ DDW DV) :=
  Bundle.TensorProduct.fiberBundle ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- The vector bundle structure of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`. -/
scoped instance vectorBundleDoubleDualExternalTensor :
    VectorBundle ℝ PSᵗ (ExternalTensor ℝ DDW DV) :=
  Bundle.TensorProduct.vectorBundle ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` is a smooth vector bundle over `N × M`. -/
scoped instance contMDiffVectorBundleDoubleDualExternalTensor :
    ContMDiffVectorBundle ∞ PSᵗ (ExternalTensor ℝ DDW DV) (J.prod I) :=
  ContMDiffVectorBundle.tensorProduct (𝕜 := ℝ) (F₁ := (G →L[ℝ] ℝ) →L[ℝ] ℝ)
    (E₁ := (ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F₂ := F →L[ℝ] ℝ)
    (E₂ := (ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-! ### The support of the transposed kernel -/

/-- **The support of the transposed kernel** is the swap of the support of the kernel: `(y, x)`
lies in the support of `Kᵗ` exactly when `(x, y)` lies in the support of `K`. -/
theorem dsupport_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    dsupport (transposeKernel K) = Prod.swap ⁻¹' dsupport K := by
  -- Read on the tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)`, `Kᵗ` is the transposed kernel
  -- on tests precomposed with a support-preserving isomorphism of tests, and the transposed kernel
  -- on tests has the swapped support.
  have h := funext (transposeKernel_apply_dualDensityExternalTensorEquiv K)
  rw [← dsupport_comp_of_surjective
    (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) DW (F →L[ℝ] ℝ) DV).surjective fun Φ ↦ by simp,
    Function.comp_def, h]
  refine (dsupport_comp_of_surjective (ContinuousLinearEquiv.surjective _)
    (tsupport_doubleDualExternalTensorEquiv (I := I) (J := J) (F' := G) (W := W) (X := DV)
      (G := F →L[ℝ] ℝ))).trans ?_
  rw [BundleTest.dsupport_transposeKernel]
  congr 1
  exact dsupport_comp_of_surjective (T := ⇑K)
    (dualDensityExternalTensorEquiv I J F V G W).surjective fun s ↦ by simp

end TauCeti.BundleDistribution
