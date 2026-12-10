/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator

/-!
# The transpose of a Schwartz kernel on vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. A distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N`
(`TauCeti.DensityBundle.KernelCoeff`) is the Schwartz kernel of the operator
`A_K = TauCeti.BundleDistribution.sectionKernelOperator K` from the tests of `W` to the
distributional sections of `V`, `⟨A_K s, φ⟩ = K (φ ⊗ s)`.

The **transpose** of `A_K` goes the other way, from the tests of the dual densities
`Hom(V, |Λ|_M)` to the distributional sections of `Hom(W, |Λ|_N)`: it sends a dual-density test
`φ` of `V` to the distributional section `s ↦ ⟨A_K s, φ⟩`. Here a test `s` of `W` is read as a
test of `Hom(Hom(W, |Λ|_N), |Λ|_N)`, the dual densities of `Hom(W, |Λ|_N)`, through fibrewise
evaluation (`TauCeti.DualDensityTest.doubleDualEquiv`). By the Schwartz kernel theorem the
transpose has a kernel, the **transposed kernel** `Kᵗ`
(`TauCeti.BundleDistribution.transposeKernel`), a distributional section of
`Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`. It is characterized by

`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)`,

for a dual-density test `ψ` of `Hom(W, |Λ|_N)`, read on the right as a test of `W`
(`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`,
`TauCeti.BundleDistribution.eq_transposeKernel_iff`). So transposing an operator swaps the two
variables of its kernel, and exchanges the coefficient bundles `V` and `Hom(W, |Λ|_N)` for
`Hom(W, |Λ|_N)` and `Hom(V, |Λ|_M)`: each factor is replaced by its density dual, which is what
pairs with it. In operator form, `⟨A_{Kᵗ} φ, s⟩ = ⟨A_K s, φ⟩`
(`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply_doubleDualEquiv_symm`).
Transposition is linear and injective.

Two comparisons connect the transposed kernel with the existing ones.

* **Kernels of operators between tests.** If `A : Γ_c(W) → Γ_c(V)` has a density transpose
  `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))`, `∫ (B φ)(t) = ∫ φ (A t)`
  (`ContinuousLinearMap.IsDensityTranspose`), then the kernel of `B` as a distributional section
  is the transposed kernel of that of `A`
  (`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`).
* **Kernels as functionals on tests of external tensor products.** Read on the tests of
  `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)`
  (`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), the transposed kernel is the transposed
  kernel `TauCeti.BundleTest.transposeKernel` of `K` read on the tests of `Hom(V, |Λ|_M) ⊠ W`,
  after evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` on the first factor
  (`TauCeti.BundleTest.doubleDualExternalTensorEquiv`)
  (`TauCeti.BundleDistribution.transposeKernel_apply_dualDensityExternalTensorEquiv`). This
  relates the transposed kernel to the test-level transposition, whose support is the swap of the
  support of the kernel (`TauCeti.BundleTest.dsupport_transposeKernel`).

## Main declarations

* `TauCeti.BundleDistribution.transposeKernel`: the transposed kernel `Kᵗ`.
* `TauCeti.BundleDistribution.transposeKernel_dualDensityProd`,
  `TauCeti.BundleDistribution.eq_transposeKernel_iff`: `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)` characterizes it.
* `TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`: its operator is the
  transpose of the operator of `K`.
* `ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`:
  the kernel of a density transpose is the transposed kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (kernels of operators between
  sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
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
local notation "Wᵈ" => fun y ↦ W y →L[ℝ] DensityBundle J N y
local notation "Vᵈ" => fun x ↦ V x →L[ℝ] DensityBundle I M x

namespace TauCeti.BundleDistribution

open BundleTest

/-- The transpose of the operator with kernel `K`: it sends a dual-density test `φ` of `V` to the
distributional section `ψ ↦ K (φ ⊗ ψ)` of `Hom(W, |Λ|_N)`, where the dual-density test `ψ` of
`Hom(W, |Λ|_N)` is read as a test of `W`. -/
private def transposeOperator
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    DualDensityTest I M F V →ₗ[ℝ] BundleDistribution J N (G →L[ℝ] ℝ) Wᵈ where
  toFun φ := ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
    ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L dualDensityProdLeftCLM φ ∘L
      DualDensityTest.doubleDualEquiv.toContinuousLinearMap)
  map_add' φ φ' := by ext ψ; simp [add_dualDensityProd]
  map_smul' c φ := by ext ψ; simp [smul_dualDensityProd]

private theorem transposeOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    transposeOperator K φ ψ = K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  simp [transposeOperator]

/-- The transpose is continuous for the weak topology of distributional sections. -/
private theorem continuous_transposeOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    Continuous fun φ ↦ transposeOperator K φ ψ := by
  refine ((map_continuous K).comp
    (dualDensityProdRightCLM (DualDensityTest.doubleDualEquiv ψ)).continuous).congr fun φ ↦ ?_
  rw [Function.comp_apply, dualDensityProdRightCLM_apply, transposeOperator_apply]

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- The **transposed kernel** `Kᵗ` of a distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over
`M × N`: the distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`
with `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)` (`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`),
where the dual-density test `ψ` of `Hom(W, |Λ|_N)` is read on the right as a test of `W`
(`TauCeti.DualDensityTest.doubleDualEquiv`). It is the Schwartz kernel of the transpose
`φ ↦ (s ↦ ⟨A_K s, φ⟩)` of the operator `A_K` with kernel `K`
(`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`).

Its type is left to elaboration, from the Schwartz kernel theorem
`LinearMap.existsUnique_sectionKernelOperator_eq`: instance search does not find the bundle
structure of the dual densities of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` from a written
type, which that theorem supplies. -/
def transposeKernel (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :=
  ((transposeOperator K).existsUnique_sectionKernelOperator_eq
    (continuous_transposeOperator_apply K)).exists.choose

private theorem sectionKernelOperator_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    sectionKernelOperator (transposeKernel K) = transposeOperator K :=
  ((transposeOperator K).existsUnique_sectionKernelOperator_eq
    (continuous_transposeOperator_apply K)).exists.choose_spec

/-- The transposed kernel on products: `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)`, with the dual-density test `ψ`
of `Hom(W, |Λ|_N)` read on the right as a test of `W`. -/
@[simp]
theorem transposeKernel_dualDensityProd
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) (φ : DualDensityTest I M F V) :
    transposeKernel K (ψ.dualDensityProd φ) =
      K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  rw [← sectionKernelOperator_apply, sectionKernelOperator_transposeKernel,
    transposeOperator_apply]

/-- A distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` is the transposed
kernel of `K` exactly when it takes the value `K (φ ⊗ ψ)` on every product `ψ ⊗ φ`. -/
theorem eq_transposeKernel_iff
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {K'} :
    K' = transposeKernel K ↔ ∀ (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ)
      (φ : DualDensityTest I M F V),
      K' (ψ.dualDensityProd φ) = K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  refine ⟨fun h ↦ h ▸ transposeKernel_dualDensityProd K, fun h ↦ sectionKernelOperator_injective ?_⟩
  rw [sectionKernelOperator_transposeKernel, sectionKernelOperator_eq_iff]
  intro ψ φ
  rw [h, transposeOperator_apply]

/-- **The operator with the transposed kernel is the transpose.** It pairs a dual-density test
`φ` of `V` with a dual-density test `ψ` of `Hom(W, |Λ|_N)` as the operator with kernel `K` pairs
`ψ`, read as a test of `W`, with `φ`. -/
theorem sectionKernelOperator_transposeKernel_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ) :
    sectionKernelOperator (transposeKernel K) φ ψ =
      sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ := by
  rw [sectionKernelOperator_transposeKernel, transposeOperator_apply, sectionKernelOperator_apply]

/-- The transpose in terms of the tests of `W`: `⟨A_{Kᵗ} φ, s⟩ = ⟨A_K s, φ⟩`, where the test `s`
of `W` is read as a dual-density test of `Hom(W, |Λ|_N)`. -/
theorem sectionKernelOperator_transposeKernel_apply_doubleDualEquiv_symm
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    sectionKernelOperator (transposeKernel K) φ (DualDensityTest.doubleDualEquiv.symm s) =
      sectionKernelOperator K s φ := by
  simp

/-- **The transposed kernel exists and is unique.** For a distributional section `K` of
`V ⊠ Hom(W, |Λ|_N)` over `M × N` there is exactly one distributional section `L` over `N × M`
whose operator is the transpose of the operator of `K`: `⟨A_L φ, ψ⟩ = ⟨A_K ψ, φ⟩` for every
dual-density test `φ` of `V` and every dual-density test `ψ` of `Hom(W, |Λ|_N)`, read on the right
as a test of `W` (`TauCeti.DualDensityTest.doubleDualEquiv`). It is
`TauCeti.BundleDistribution.transposeKernel`. -/
theorem existsUnique_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ∃! L, ∀ (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) Wᵈ),
      sectionKernelOperator L φ ψ =
        sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ :=
  ⟨transposeKernel K, sectionKernelOperator_transposeKernel_apply K,
    fun _ h ↦ eq_transposeKernel_iff.2 fun ψ φ ↦ by simpa using h φ ψ⟩

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernel_add
    (K₁ K₂ : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (K₁ + K₂) = transposeKernel K₁ + transposeKernel K₂ :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- The transposed kernel of a multiple is the multiple of the transposed kernel. -/
@[simp]
theorem transposeKernel_smul (c : ℝ)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (c • K) = c • transposeKernel K :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernel_zero :
    transposeKernel (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) = 0 :=
  (eq_transposeKernel_iff.2 fun _ _ ↦ by simp).symm

/-- A kernel is determined by its transposed kernel. -/
theorem transposeKernel_injective :
    Function.Injective (transposeKernel (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) := by
  intro K K' h
  refine (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
    (ext_dualDensityProd fun φ s ↦ ?_)
  -- Evaluate both transposed kernels on `s ⊗ φ`, with `s` read as a dual-density test.
  simpa using congrArg (fun T ↦ T ((DualDensityTest.doubleDualEquiv.symm s).dualDensityProd φ)) h

/-- **The transposed kernel as a functional on tests of external tensor products.** Read on the
tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)`
(`TauCeti.BundleTest.dualDensityExternalTensorEquiv`), the transposed kernel of `K` is
`TauCeti.BundleTest.transposeKernel` of `K` read on the tests of `Hom(V, |Λ|_M) ⊠ W`, after
evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv`). -/
theorem transposeKernel_apply_dualDensityExternalTensorEquiv
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ∀ Φ, transposeKernel K (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) Wᵈ (F →L[ℝ] ℝ) Vᵈ Φ) =
      BundleTest.transposeKernel
        (((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K).comp
          (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)
        (doubleDualExternalTensorEquiv I J G W Vᵈ (G := F →L[ℝ] ℝ) Φ) := by
  -- Instance search does not find the norm on the model fibre `(G →L[ℝ] ℝ) →L[ℝ] ℝ` of the
  -- double-dual bundle while it unifies the scalar ring homomorphism, so it is supplied here.
  let : NormedAddCommGroup ((G →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have h : ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm (transposeKernel K)).comp
      (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) Wᵈ (F →L[ℝ] ℝ) Vᵈ).toContinuousLinearMap =
      (BundleTest.transposeKernel
        (((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K).comp
          (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap)).comp
        (doubleDualExternalTensorEquiv I J G W Vᵈ (G := F →L[ℝ] ℝ)).toContinuousLinearMap :=
    ext_externalTensor fun _ _ ↦ by simp
  exact fun Φ ↦ DFunLike.congr_fun h Φ

end TauCeti.BundleDistribution

open TauCeti.BundleDistribution

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]

/-- **The kernel of a density transpose is the transposed kernel.** Let
`A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle tests over `N` and `M`, and
`B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a density transpose of it,
`∫ (B φ) (t) = ∫ φ (A t)` (`ContinuousLinearMap.IsDensityTranspose`). Then the Schwartz kernel of
`B`, a distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`, is the
transposed kernel of the Schwartz kernel of `A`. -/
theorem ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel
    {A : BundleTest J G W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W} (hAB : A.IsDensityTranspose B) :
    B.sectionSchwartzKernelDistribution = transposeKernel A.sectionSchwartzKernelDistribution := by
  refine eq_transposeKernel_iff.2 fun ψ φ ↦ ?_
  -- Both sides integrate the density `y ↦ (B φ) y (u y)`, `u` the test of `W` read from `ψ`.
  rw [sectionSchwartzKernelDistribution_dualDensityProd,
    sectionSchwartzKernelDistribution_dualDensityProd,
    BundleDistribution.ofSection_apply ((B φ).contMDiff.continuous.locallyIntegrableSection J),
    BundleDistribution.ofSection_apply
      ((A (DualDensityTest.doubleDualEquiv ψ)).contMDiff.continuous.locallyIntegrableSection I)]
  -- Evaluating `B φ y` at the test of `W` read from `ψ` is evaluating `ψ y` at `B φ y`.
  simpa only [DualDensityTest.apply_doubleDualEquiv_apply] using
    isDensityTranspose_iff.1 hAB φ (DualDensityTest.doubleDualEquiv ψ)
