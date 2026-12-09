/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator

/-!
# The transpose of a Schwartz kernel with values in densities

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. In the form of Hörmander, §6.3, of the Schwartz kernel theorem, an operator
from the tests of `W` to the distributional sections of `V` has a kernel `K`, a distributional
section of the coefficient bundle `V ⊠ Hom(W, |Λ|_N)` over `M × N`
(`TauCeti.DensityBundle.KernelCoeff`), with `⟨A s, φ⟩ = K (φ ⊗ s)`
(`TauCeti.BundleDistribution.sectionKernelOperator`). The transpose of such an operator goes from
the `V`-dual densities to the distributional sections of `Hom(W, |Λ|_N)`, so its kernel lives on
`N × M`, with coefficients in `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)`.

**Transposing a kernel swaps its two variables, with dual and density coefficients.** The
transposed kernel `Kᵗ` (`TauCeti.BundleDistribution.transposeKernel`) is the distributional
section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M` with

`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ♭)`

for every dual-density test `ψ` of `Hom(W, |Λ|_N)` and every dual-density test `φ` of `V`, where
`ψ♭` is the test of `W` corresponding to `ψ` under evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.DualDensityTest.doubleDualEquiv`); these values determine it
(`TauCeti.BundleDistribution.eq_transposeKernel_iff`). It is the transposed kernel
`TauCeti.BundleTest.transposeKernel` on the tests of `Hom(V, |Λ|_M) ⊠ W`, read on the
`V ⊠ Hom(W, |Λ|_N)`-dual densities through `TauCeti.BundleTest.dualDensityExternalTensorEquiv`, and
on the dual densities of the transposed coefficient bundle through the same identification and the
inverse of evaluation (`TauCeti.BundleTest.doubleDualExternalTensorEquiv`).

* The operator with kernel `Kᵗ` is the transpose of the operator with kernel `K`:
  `⟨A_{Kᵗ} φ, ψ⟩ = ⟨A_K ψ♭, φ⟩`
  (`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`).
* The kernel of a density transpose `B` of an operator `A` between bundle tests,
  `∫ (B φ)(t) = ∫ φ (A t)`, is the transposed kernel of `A`
  (`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`).
  This is the form, for kernels with values in densities, of
  `ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernel_apply_eq_transposeKernel`.
* `(y, x)` lies in the support of `Kᵗ` exactly when `(x, y)` lies in that of `K`
  (`TauCeti.BundleDistribution.dsupport_transposeKernel`).
* Transposition is linear and injective (`TauCeti.BundleDistribution.transposeKernel_add`,
  `TauCeti.BundleDistribution.transposeKernel_smul`,
  `TauCeti.BundleDistribution.transposeKernel_injective`).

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
transposed kernel outside this namespace need `open scoped TauCeti.BundleDistribution`.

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

/-! ### The transposed kernel -/

/-- The **transposed kernel** of a distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N`:
the distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M` taking the
value `K (φ ⊗ ψ♭)` on every product `ψ ⊗ φ`, where `ψ♭` is the test of `W` corresponding to the
dual-density test `ψ` of `Hom(W, |Λ|_N)`
(`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`).
If `K` is the kernel of an operator `A`, `⟨A s, φ⟩ = K (φ ⊗ s)`, then `Kᵗ` is the kernel of the
transpose `φ ↦ (ψ ↦ ⟨A ψ♭, φ⟩)` of `A`
(`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`). -/
def transposeKernel (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    BundleDistribution (J.prod I) (N × M) PKᵗ (KernelCoeff I DW DV) :=
  ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _ <|
    BundleTest.transposeKernel ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L
      (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap) ∘L
      (doubleDualExternalTensorEquiv I J G W DV (G := F →L[ℝ] ℝ)).toContinuousLinearMap ∘L
      (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) DW (F →L[ℝ] ℝ) DV).symm.toContinuousLinearMap

/-- The transposed kernel is the transposed kernel of `K` on the tests of `Hom(V, |Λ|_M) ⊠ W`, read
through the identifications of kernel tests on both sides. -/
private theorem transposeKernel_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) (Φ) :
    transposeKernel K Φ =
      BundleTest.transposeKernel ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L
        (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)
        (doubleDualExternalTensorEquiv I J G W DV (G := F →L[ℝ] ℝ)
          ((dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) DW (F →L[ℝ] ℝ) DV).symm Φ)) :=
  (rfl)

/-- The transposed kernel is the transposed kernel of `K` on the tests of `Hom(V, |Λ|_M) ⊠ W`,
precomposed with the identification of kernel tests on the transposed side, and that kernel is `K`
precomposed with the identification of kernel tests on the original side. -/
private theorem coe_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ⇑(transposeKernel K) =
      ⇑(BundleTest.transposeKernel ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L
        (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)) ∘
        (⇑(doubleDualExternalTensorEquiv I J G W DV (G := F →L[ℝ] ℝ)) ∘
          ⇑(dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) DW (F →L[ℝ] ℝ) DV).symm) :=
  (rfl)

/-- **The transposed kernel swaps the two factors of a product**: `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ♭)`,
where `ψ♭` is the test of `W` corresponding to the dual-density test `ψ` of `Hom(W, |Λ|_N)`. -/
@[simp]
theorem transposeKernel_dualDensityProd
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) DW) (φ : DualDensityTest I M F V) :
    transposeKernel K (ψ.dualDensityProd φ) =
      K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  simp [transposeKernel_apply]

/-- A distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` is the transposed
kernel of `K` exactly when it takes the value `K (φ ⊗ ψ♭)` on every product `ψ ⊗ φ`. -/
theorem eq_transposeKernel_iff {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)}
    {K' : BundleDistribution (J.prod I) (N × M) PKᵗ (KernelCoeff I DW DV)} :
    K' = transposeKernel K ↔ ∀ (ψ : DualDensityTest J N (G →L[ℝ] ℝ) DW)
      (φ : DualDensityTest I M F V),
      K' (ψ.dualDensityProd φ) = K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  refine ⟨fun h ψ φ ↦ h ▸ transposeKernel_dualDensityProd K ψ φ, fun h ↦ ?_⟩
  refine (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
    (ext_dualDensityProd fun ψ φ ↦ ?_)
  simp only [ContinuousLinearMap.toUniformConvergenceCLM_symm_apply, h,
    transposeKernel_dualDensityProd]

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernel_add (K₁ K₂ : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (K₁ + K₂) = transposeKernel K₁ + transposeKernel K₂ :=
  (eq_transposeKernel_iff.2 fun ψ φ ↦ by simp).symm

/-- The transposed kernel of a multiple is the multiple of the transposed kernel. -/
@[simp]
theorem transposeKernel_smul (c : ℝ)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (c • K) = c • transposeKernel K :=
  (eq_transposeKernel_iff.2 fun ψ φ ↦ by simp).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernel_zero :
    transposeKernel (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) = 0 := by
  simpa using transposeKernel_smul 0
    (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))

/-- A kernel is determined by its transposed kernel: every test of `W` is `ψ♭` for a dual-density
test `ψ` of `Hom(W, |Λ|_N)`. -/
theorem transposeKernel_injective :
    Function.Injective (transposeKernel (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) := by
  intro K K' h
  refine (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
    (ext_dualDensityProd fun φ s ↦ ?_)
  obtain ⟨ψ, rfl⟩ := (DualDensityTest.doubleDualEquiv (I := J) (F := G) (V := W)).surjective s
  simpa using congrArg (fun T ↦ T (ψ.dualDensityProd φ)) h

/-- **The operator of the transposed kernel is the transpose of the operator of the kernel.** For
a dual-density test `φ` of `V` and a dual-density test `ψ` of `Hom(W, |Λ|_N)`, the operator with
kernel `Kᵗ` pairs `φ` with `ψ` to the pairing of the operator with kernel `K`, applied to `ψ♭`,
with `φ`: `⟨A_{Kᵗ} φ, ψ⟩ = ⟨A_K ψ♭, φ⟩`. -/
theorem sectionKernelOperator_transposeKernel_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) DW) :
    sectionKernelOperator (transposeKernel K) φ ψ =
      sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ := by
  rw [sectionKernelOperator_apply, sectionKernelOperator_apply, transposeKernel_dualDensityProd]

/-- **The support of the transposed kernel** is the swap of the support of the kernel: `(y, x)`
lies in the support of `Kᵗ` exactly when `(x, y)` lies in the support of `K`. -/
theorem dsupport_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    dsupport (transposeKernel K) = Prod.swap ⁻¹' dsupport K := by
  -- `Kᵗ` is the transposed kernel on tests precomposed with two support-preserving isomorphisms
  -- of kernel tests, and the transposed kernel on tests has the swapped support.
  rw [coe_transposeKernel]
  refine (dsupport_comp_of_surjective ?_ ?_).trans ?_
  · exact (ContinuousLinearEquiv.surjective _).comp (ContinuousLinearEquiv.surjective _)
  · exact fun Φ ↦ (tsupport_doubleDualExternalTensorEquiv _).trans
      (tsupport_dualDensityExternalTensorEquiv_symm Φ)
  rw [BundleTest.dsupport_transposeKernel]
  congr 1
  exact dsupport_comp_of_surjective (T := ⇑K)
    (dualDensityExternalTensorEquiv I J F V G W).surjective fun s ↦ by simp

end TauCeti.BundleDistribution

/-! ### The kernel of a density transpose -/

namespace ContinuousLinearMap.IsDensityTranspose

open scoped TauCeti.BundleDistribution

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The kernel of a density transpose is the transposed kernel**, for kernels with values in
densities. Let `A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle tests over `N` and
`M`, and `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a density transpose of it,
`∫ (B φ)(t) = ∫ φ (A t)` (`ContinuousLinearMap.IsDensityTranspose`). Then the kernel of `B`, a
distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`), is the transposed kernel of the kernel of
`A` (`TauCeti.BundleDistribution.transposeKernel`). -/
theorem sectionSchwartzKernelDistribution_eq_transposeKernel
    {A : BundleTest J G W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W} (hAB : A.IsDensityTranspose B) :
    B.sectionSchwartzKernelDistribution =
      BundleDistribution.transposeKernel A.sectionSchwartzKernelDistribution := by
  refine BundleDistribution.eq_transposeKernel_iff.2 fun ψ φ ↦ ?_
  simp [sectionSchwartzKernelDistribution_apply, hAB.sectionSchwartzKernel_apply_eq_transposeKernel]

end ContinuousLinearMap.IsDensityTranspose
