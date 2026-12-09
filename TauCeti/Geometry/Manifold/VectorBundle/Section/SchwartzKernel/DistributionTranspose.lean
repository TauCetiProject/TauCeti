/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator

/-!
# The transpose of an operator with a Schwartz kernel on vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. A distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N` is the
Schwartz kernel of the operator `A_K` from the tests of `W` to the distributional sections of `V`,
`⟨A_K s, φ⟩ = K (φ ⊗ s)` (`TauCeti.BundleDistribution.sectionKernelOperator`).

The **transpose** of `A_K` sends a dual-density test `φ` of `V` to the functional
`s ↦ ⟨A_K s, φ⟩` on the tests of `W`. Through fibrewise evaluation
`W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`, which identifies the tests of `W` with the dual-density tests of
`Hom(W, |Λ|_N)` (`TauCeti.DualDensityTest.doubleDualEquiv`, written `ev⁻¹` below), this functional
is a distributional section of `Hom(W, |Λ|_N)`. So the transpose is an operator from the tests of
`Hom(V, |Λ|_M)` to the distributional sections of `Hom(W, |Λ|_N)`, and by the Schwartz kernel
theorem (`LinearMap.existsUnique_sectionKernelOperator_eq`) it has a unique kernel, the
**transposed kernel** `Kᵗ` (`TauCeti.BundleDistribution.transposeKernel`): a distributional section
over `N × M` of the bundle

`Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)`,

with `⟨A_{Kᵗ} φ, ψ⟩ = ⟨A_K (ev⁻¹ ψ), φ⟩`
(`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`). On products this reads

`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ev⁻¹ ψ)`

(`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`): transposing swaps the two variables
of the kernel. The factors of the coefficient bundle trade places as well: `Hom(W, |Λ|_N)` becomes
the value bundle, and `V` enters as `Hom(Hom(V, |Λ|_M), |Λ|_M)`, the bundle whose dual-density
tests are the tests of `Hom(V, |Λ|_M)`, isomorphic to `V` by evaluation.

* The transposed kernel is characterized by this identity
  (`TauCeti.BundleDistribution.eq_transposeKernel_iff`), and transposition is linear and injective
  (`TauCeti.BundleDistribution.transposeKernel_add`,
  `TauCeti.BundleDistribution.transposeKernel_smul`,
  `TauCeti.BundleDistribution.transposeKernel_injective`).
* **Density transposes.** If `B` is a density transpose of a continuous linear map `A` between
  bundle tests, `∫ (B φ) (t) = ∫ φ (A t)` (`ContinuousLinearMap.IsDensityTranspose`), then the
  kernel of `B` as a distributional section is the transposed kernel of that of `A`
  (`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernelDistribution_eq_transposeKernel`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transposed operator) and §6.3 (kernels of operators
  between sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

open TauCeti TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]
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
local notation "V'" => fun x : M ↦ V x →L[ℝ] DensityBundle I M x
local notation "W'" => fun y : N ↦ W y →L[ℝ] DensityBundle J N y

namespace TauCeti.BundleDistribution

/-- **The transposed kernel exists and is unique.** For a distributional section `K` of
`V ⊠ Hom(W, |Λ|_N)` over `M × N` there is exactly one distributional section `L` of
`Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M` whose operator is the transpose of the
operator of `K`: `⟨A_L φ, ψ⟩ = ⟨A_K (ev⁻¹ ψ), φ⟩` for every dual-density test `φ` of `V` and
every dual-density test `ψ` of `Hom(W, |Λ|_N)`, where
`ev⁻¹ = TauCeti.DualDensityTest.doubleDualEquiv` identifies the latter with the tests of `W`. -/
theorem existsUnique_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    ∃! L, ∀ (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) W'),
      sectionKernelOperator L φ ψ =
        sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ := by
  let K₀ := (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K
  -- The transposed operator `φ ↦ (ψ ↦ K (φ ⊗ ev⁻¹ ψ))`.
  let A : DualDensityTest I M F V →ₗ[ℝ] BundleDistribution J N (G →L[ℝ] ℝ) W' :=
    { toFun φ := ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
        (K₀ ∘L BundleTest.dualDensityProdLeftCLM φ ∘L
          (DualDensityTest.doubleDualEquiv (V := W)).toContinuousLinearMap)
      map_add' φ φ' := by ext ψ; simp [K₀, BundleTest.add_dualDensityProd]
      map_smul' c φ := by ext ψ; simp [K₀, BundleTest.smul_dualDensityProd] }
  obtain ⟨L, hL, huniq⟩ := A.existsUnique_sectionKernelOperator_eq fun ψ ↦
    ((map_continuous K₀).comp
      (BundleTest.dualDensityProdRightCLM (DualDensityTest.doubleDualEquiv ψ)).continuous).congr
        fun φ ↦ by simp [A, K₀]
  refine ⟨L, fun φ ψ ↦ by rw [hL]; simp [A, K₀], fun L' hL' ↦ huniq L' ?_⟩
  ext φ ψ
  rw [hL']
  simp [A, K₀]

/-- The **transposed kernel** of a distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N`:
the distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M` which is
the kernel of the transpose of the operator of `K`
(`TauCeti.BundleDistribution.sectionKernelOperator_transposeKernel_apply`). On products it is
`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ev⁻¹ ψ)` (`TauCeti.BundleDistribution.transposeKernel_dualDensityProd`).

Its type is left to elaboration: instance search does not find the bundle structure of the
coefficient bundle `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)`, which the kernel theorem
`TauCeti.BundleDistribution.existsUnique_transposeKernel` supplies. -/
def transposeKernel (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :=
  (existsUnique_transposeKernel K).exists.choose

/-- **The operator of the transposed kernel is the transposed operator**:
`⟨A_{Kᵗ} φ, ψ⟩ = ⟨A_K (ev⁻¹ ψ), φ⟩`. -/
theorem sectionKernelOperator_transposeKernel_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) W') :
    sectionKernelOperator (transposeKernel K) φ ψ =
      sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ :=
  (existsUnique_transposeKernel K).exists.choose_spec φ ψ

/-- **Transposing swaps the variables of a kernel**: `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ev⁻¹ ψ)`. -/
@[simp]
theorem transposeKernel_dualDensityProd
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (ψ : DualDensityTest J N (G →L[ℝ] ℝ) W') (φ : DualDensityTest I M F V) :
    transposeKernel K (ψ.dualDensityProd φ) =
      K (φ.dualDensityProd (DualDensityTest.doubleDualEquiv ψ)) := by
  simpa using sectionKernelOperator_transposeKernel_apply K φ ψ

/-- A distributional section over `N × M` is the transposed kernel of `K` exactly when its operator
is the transpose of the operator of `K`. -/
theorem eq_transposeKernel_iff
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)} {L} :
    L = transposeKernel K ↔
      ∀ (φ : DualDensityTest I M F V) (ψ : DualDensityTest J N (G →L[ℝ] ℝ) W'),
        sectionKernelOperator L φ ψ =
          sectionKernelOperator K (DualDensityTest.doubleDualEquiv ψ) φ :=
  ⟨fun h ↦ h ▸ sectionKernelOperator_transposeKernel_apply K,
    fun h ↦ (existsUnique_transposeKernel K).unique h
      (sectionKernelOperator_transposeKernel_apply K)⟩

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernel_add
    (K₁ K₂ : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (K₁ + K₂) = transposeKernel K₁ + transposeKernel K₂ :=
  (eq_transposeKernel_iff.2 fun φ ψ ↦ by simp).symm

/-- The transposed kernel of a multiple is the multiple of the transposed kernel. -/
@[simp]
theorem transposeKernel_smul (c : ℝ)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    transposeKernel (c • K) = c • transposeKernel K :=
  (eq_transposeKernel_iff.2 fun φ ψ ↦ by simp).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernel_zero :
    transposeKernel (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) = 0 := by
  simpa using transposeKernel_smul 0 (0 : BundleDistribution (I.prod J) (M × N) PK
    (KernelCoeff J V W))

/-- A kernel is determined by its transposed kernel. -/
theorem transposeKernel_injective :
    Function.Injective
      (transposeKernel (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) := by
  intro K K' h
  refine sectionKernelOperator_injective (LinearMap.ext fun s ↦ ?_)
  ext φ
  -- Every test `s` of `W` is `ev⁻¹ ψ` for a dual-density test `ψ` of `Hom(W, |Λ|_N)`.
  obtain ⟨ψ, rfl⟩ := (DualDensityTest.doubleDualEquiv (V := W) (I := J)).surjective s
  rw [← sectionKernelOperator_transposeKernel_apply, ← sectionKernelOperator_transposeKernel_apply,
    h]

end TauCeti.BundleDistribution

/-! ### Kernels of density transposes -/

namespace ContinuousLinearMap.IsDensityTranspose

open TauCeti.BundleDistribution

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

/-- **The kernel of a density transpose is the transposed kernel.** Let `A : Γ_c(W) → Γ_c(V)` be a
continuous linear map between bundle tests and `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a
density transpose of it, `∫ (B φ) (t) = ∫ φ (A t)`. Then the Schwartz kernel of `B`, a
distributional section of `Hom(W, |Λ|_N) ⊠ Hom(Hom(V, |Λ|_M), |Λ|_M)` over `N × M`, is the
transposed kernel of the Schwartz kernel of `A`, a distributional section of `V ⊠ Hom(W, |Λ|_N)`
over `M × N`. -/
theorem sectionSchwartzKernelDistribution_eq_transposeKernel
    {A : BundleTest J G W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W} (hAB : A.IsDensityTranspose B) :
    B.sectionSchwartzKernelDistribution = transposeKernel A.sectionSchwartzKernelDistribution := by
  refine eq_transposeKernel_iff.2 fun φ ψ ↦ ?_
  rw [sectionKernelOperator_sectionSchwartzKernelDistribution_apply,
    sectionKernelOperator_sectionSchwartzKernelDistribution_apply,
    BundleDistribution.ofSection_apply ((B φ).contMDiff.continuous.locallyIntegrableSection J),
    BundleDistribution.ofSection_apply
      ((A (DualDensityTest.doubleDualEquiv ψ)).contMDiff.continuous.locallyIntegrableSection I),
    ← isDensityTranspose_iff.1 hAB]
  -- `ψ y` evaluates the density-valued functional `B φ y` at the vector `ev⁻¹ (ψ y)` of `W y`.
  simp only [DualDensityTest.apply_doubleDualEquiv_apply]

end ContinuousLinearMap.IsDensityTranspose
