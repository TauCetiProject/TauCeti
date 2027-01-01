/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.DualDensityTest.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Support

/-!
# The transpose of a Schwartz kernel of complex bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional real
models, and let `V → M` and `W → N` be finite-rank smooth complex vector bundles, with bundles of
complex-linear dual densities `Vᵈ = Hom_ℂ(V, ℂ ⊗ |Λ|_M)` and `Wᵈ = Hom_ℂ(W, ℂ ⊗ |Λ|_N)`
(`TauCeti.DensityBundle.ComplexDual`). A distributional section `K` of `V ⊠ Wᵈ` over `M × N` is the
Schwartz kernel of a complex-linear operator `A_K` from the tests of `W` to the distributional
sections of `V`, `⟨A_K t, φ⟩ = K (φ ⊗ t)`
(`TauCeti.BundleDistribution.sectionKernelOperatorComplex`).

The transpose of `A_K` is the complex-linear operator from the tests of `Vᵈ` to the distributional
sections of `Wᵈ` with `⟨(A_K)ᵗ φ, ψ⟩ = ⟨A_K ψ, φ⟩`. On the right, the test `φ` of `Vᵈ` is read as a
dual-density test of `V` by taking its real part (`TauCeti.BundleTest.complexDualEquiv`), and the
dual-density test `ψ` of `Wᵈ` is read as a test of `W`
(`TauCeti.DualDensityTest.complexDoubleDualEquiv`). Its Schwartz kernel is the **transposed kernel**
`Kᵗ` (`TauCeti.BundleDistribution.transposeKernelComplex`), a distributional section of the complex
bundle `Wᵈ ⊠ Hom_ℂ(Vᵈ, ℂ ⊗ |Λ|_M)` over `N × M`. It is characterized by

`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)`.

So transposition swaps the two variables of the kernel and replaces each coefficient bundle by its
complex density dual. This is the version for complex bundles of
`TauCeti.BundleDistribution.transposeKernel`, and its coefficient bundle is again of the kind that
the kernel theorem for complex bundles uses.

## Main declarations

* `TauCeti.BundleDistribution.transposeKernelComplex`: the transposed kernel, characterized by its
  values on products (`TauCeti.BundleDistribution.eq_transposeKernelComplex_iff`) and by its
  operator (`TauCeti.BundleDistribution.existsUnique_transposeKernelComplex`).
* `TauCeti.BundleDistribution.transposeKernelComplex_constSMulCLM`: transposition is complex-linear.
* `TauCeti.BundleDistribution.dsupport_transposeKernelComplex`: the support of `Kᵗ` is the swap of
  the support of `K`.
* `ContinuousLinearMap.IsDensityTranspose.complexTranspose`: the density transpose of a
  complex-linear operator `B` between bundle tests, as a complex-linear operator from the tests of
  `Vᵈ` to those of `Wᵈ`.
  Its Schwartz kernel is the transposed kernel of that of `B`
  (`sectionSchwartzKernelDistributionComplex_complexTranspose`, in the same namespace).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose) and §6.3 (kernels of operators between
  sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set Topology
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM TauCeti.Complexification

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "KerC" => KernelCoeffComplex J V W
local notation "PKC" => ProjectiveTensor ℂ F (ComplexDualModel G)
local notation "F'" => ComplexDualModel F
local notation "G'" => ComplexDualModel G
local notation "Vᵈ" => ComplexDual I V
local notation "Wᵈ" => ComplexDual J W
local notation "KerCᵗ" => KernelCoeffComplex I Wᵈ Vᵈ
local notation "PKCᵗ" => ProjectiveTensor ℂ G' (ComplexDualModel F')

namespace TauCeti.BundleDistribution

/-- The transpose of the operator with complex kernel `K`: it sends a test `φ` of
`Hom_ℂ(V, ℂ ⊗ |Λ|_M)` to the distributional section `ψ ↦ K (Re φ ⊗ ψ)` of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)`,
where the dual-density test `ψ` is read as a test of `W`. -/
private def transposeOperatorComplex (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    BundleTest I F' Vᵈ →ₗ[ℝ] BundleDistribution J N G' Wᵈ where
  toFun φ := ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
    ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L
      dualDensityProdComplexLeftCLM (complexDualEquiv φ) ∘L
        DualDensityTest.complexDoubleDualEquiv.toContinuousLinearMap)
  map_add' φ φ' := by ext ψ; simp [add_dualDensityProdComplex]
  map_smul' c φ := by ext ψ; simp [smul_dualDensityProdComplex]

private theorem transposeOperatorComplex_apply
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (φ : BundleTest I F' Vᵈ)
    (ψ : DualDensityTest J N G' Wᵈ) :
    transposeOperatorComplex K φ ψ =
      K ((complexDualEquiv φ).dualDensityProdComplex
        (DualDensityTest.complexDoubleDualEquiv ψ)) := by
  simp [transposeOperatorComplex]

/-- The transpose is continuous for the weak topology of distributional sections. -/
private theorem continuous_transposeOperatorComplex_apply
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (ψ : DualDensityTest J N G' Wᵈ) :
    Continuous fun φ ↦ transposeOperatorComplex K φ ψ := by
  refine ((map_continuous K).comp
    ((dualDensityProdComplexRightCLM (DualDensityTest.complexDoubleDualEquiv ψ)).continuous.comp
      complexDualEquiv.continuous)).congr fun φ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, dualDensityProdComplexRightCLM_apply,
    transposeOperatorComplex_apply]

/-- The transpose is complex-linear. -/
private theorem transposeOperatorComplex_I_smul
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (φ : BundleTest I F' Vᵈ) :
    transposeOperatorComplex K (Complex.I • φ) =
      constSMulCLM Complex.I (transposeOperatorComplex K φ) := by
  ext ψ
  rw [constSMulCLM_apply, transposeOperatorComplex_apply, transposeOperatorComplex_apply,
    complexDualEquiv_smul, DualDensityTest.complexDoubleDualEquiv_precompCLM_fiberSMulCLM,
    dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM]

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- The **transposed kernel** `Kᵗ` of a distributional section `K` of the complex bundle
`V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N`: the distributional section of
`Hom_ℂ(W, ℂ ⊗ |Λ|_N) ⊠ Hom_ℂ(Hom_ℂ(V, ℂ ⊗ |Λ|_M), ℂ ⊗ |Λ|_M)` over `N × M` with
`Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)`
(`TauCeti.BundleDistribution.transposeKernelComplex_dualDensityProdComplex`). On the right, `φ` is
read as a dual-density test of `V` through its real part (`TauCeti.BundleTest.complexDualEquiv`) and
`ψ` as a test of `W` (`TauCeti.DualDensityTest.complexDoubleDualEquiv`). It is the Schwartz kernel
of the transpose of the operator with kernel `K`
(`TauCeti.BundleDistribution.sectionKernelOperatorComplex_transposeKernelComplex_apply`). -/
def transposeKernelComplex (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    BundleDistribution (J.prod I) (N × M) PKCᵗ KerCᵗ :=
  ((transposeOperatorComplex K).existsUnique_sectionKernelOperatorComplex_eq
    (continuous_transposeOperatorComplex_apply K)
    (transposeOperatorComplex_I_smul K)).exists.choose

private theorem sectionKernelOperatorComplex_transposeKernelComplex
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    (sectionKernelOperatorComplex J I G' Wᵈ F' Vᵈ (transposeKernelComplex K)).toLinearMap =
      transposeOperatorComplex K :=
  ((transposeOperatorComplex K).existsUnique_sectionKernelOperatorComplex_eq
    (continuous_transposeOperatorComplex_apply K)
    (transposeOperatorComplex_I_smul K)).exists.choose_spec

/-- **The operator with the transposed kernel is the transpose.** It pairs a test `φ` of
`Hom_ℂ(V, ℂ ⊗ |Λ|_M)` with a dual-density test `ψ` of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)` as the operator with
kernel `K` pairs `ψ`, read as a test of `W`, with the real part of `φ`. -/
theorem sectionKernelOperatorComplex_transposeKernelComplex_apply
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (φ : BundleTest I F' Vᵈ)
    (ψ : DualDensityTest J N G' Wᵈ) :
    sectionKernelOperatorComplex J I G' Wᵈ F' Vᵈ (transposeKernelComplex K) φ ψ =
      sectionKernelOperatorComplex I J F V G W K (DualDensityTest.complexDoubleDualEquiv ψ)
        (complexDualEquiv φ) := by
  rw [← ContinuousLinearMap.coe_coe, sectionKernelOperatorComplex_transposeKernelComplex,
    transposeOperatorComplex_apply, sectionKernelOperatorComplex_apply]

/-- The transposed kernel on products: `Kᵗ (ψ ⊗ φ) = K (φ ⊗ ψ)`, with `φ` read on the right as a
dual-density test of `V` and `ψ` as a test of `W`. -/
@[simp]
theorem transposeKernelComplex_dualDensityProdComplex
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (ψ : DualDensityTest J N G' Wᵈ)
    (φ : BundleTest I F' Vᵈ) :
    transposeKernelComplex K (ψ.dualDensityProdComplex φ) =
      K ((complexDualEquiv φ).dualDensityProdComplex
        (DualDensityTest.complexDoubleDualEquiv ψ)) := by
  rw [← sectionKernelOperatorComplex_apply,
    sectionKernelOperatorComplex_transposeKernelComplex_apply, sectionKernelOperatorComplex_apply]

/-- A distributional section of `Hom_ℂ(W, ℂ ⊗ |Λ|_N) ⊠ Hom_ℂ(Hom_ℂ(V, ℂ ⊗ |Λ|_M), ℂ ⊗ |Λ|_M)` is
the transposed kernel of `K` exactly when it takes the value `K (Re φ ⊗ ψ)` on every product
`ψ ⊗ φ`. -/
theorem eq_transposeKernelComplex_iff {K : BundleDistribution (I.prod J) (M × N) PKC KerC}
    {K' : BundleDistribution (J.prod I) (N × M) PKCᵗ KerCᵗ} :
    K' = transposeKernelComplex K ↔ ∀ (ψ : DualDensityTest J N G' Wᵈ) (φ : BundleTest I F' Vᵈ),
      K' (ψ.dualDensityProdComplex φ) =
        K ((complexDualEquiv φ).dualDensityProdComplex
          (DualDensityTest.complexDoubleDualEquiv ψ)) :=
  ⟨fun h ↦ h ▸ transposeKernelComplex_dualDensityProdComplex K,
    fun h ↦ BundleDistribution.ext_dualDensityProdComplex fun ψ φ ↦ by
      rw [h, transposeKernelComplex_dualDensityProdComplex]⟩

/-- The transpose in terms of the tests of `W` and the dual-density tests of `V`:
`⟨A_{Kᵗ} φ, t⟩ = ⟨A_K t, φ⟩`, where `t` is read as a dual-density test of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)` and
`φ` as a test of `Hom_ℂ(V, ℂ ⊗ |Λ|_M)`. -/
theorem sectionKernelOperatorComplex_transposeKernelComplex_symm_apply_symm
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    sectionKernelOperatorComplex J I G' Wᵈ F' Vᵈ (transposeKernelComplex K)
        (complexDualEquiv.symm φ) (DualDensityTest.complexDoubleDualEquiv.symm t) =
      sectionKernelOperatorComplex I J F V G W K t φ := by
  rw [sectionKernelOperatorComplex_transposeKernelComplex_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- **The transposed kernel exists and is unique.** For a distributional section `K` of
`V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N` there is exactly one distributional section `L` over `N × M`
whose operator is the transpose of the operator of `K`. It is
`TauCeti.BundleDistribution.transposeKernelComplex`. -/
theorem existsUnique_transposeKernelComplex
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    ∃! L : BundleDistribution (J.prod I) (N × M) PKCᵗ KerCᵗ,
      ∀ (φ : BundleTest I F' Vᵈ) (ψ : DualDensityTest J N G' Wᵈ),
        sectionKernelOperatorComplex J I G' Wᵈ F' Vᵈ L φ ψ =
          sectionKernelOperatorComplex I J F V G W K (DualDensityTest.complexDoubleDualEquiv ψ)
            (complexDualEquiv φ) :=
  ⟨transposeKernelComplex K, sectionKernelOperatorComplex_transposeKernelComplex_apply K,
    fun _ h ↦ eq_transposeKernelComplex_iff.2 fun ψ φ ↦ by
      simpa only [sectionKernelOperatorComplex_apply] using h φ ψ⟩

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernelComplex_add (K₁ K₂ : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    transposeKernelComplex (K₁ + K₂) = transposeKernelComplex K₁ + transposeKernelComplex K₂ :=
  (eq_transposeKernelComplex_iff.2 fun ψ φ ↦ by
    rw [_root_.add_apply, _root_.add_apply, transposeKernelComplex_dualDensityProdComplex,
      transposeKernelComplex_dualDensityProdComplex]).symm

/-- **Transposition is complex-linear**: the transposed kernel of the multiple `c K` of a kernel by
a complex number `c` is `c Kᵗ`. -/
@[simp]
theorem transposeKernelComplex_constSMulCLM (c : ℂ)
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    transposeKernelComplex (constSMulCLM c K) = constSMulCLM c (transposeKernelComplex K) :=
  (eq_transposeKernelComplex_iff.2 fun ψ φ ↦ by
    rw [constSMulCLM_apply, constSMulCLM_apply, precompCLM_fiberSMulCLM_dualDensityProdComplex,
      precompCLM_fiberSMulCLM_dualDensityProdComplex,
      transposeKernelComplex_dualDensityProdComplex,
      DualDensityTest.complexDoubleDualEquiv_precompCLM_fiberSMulCLM,
      dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM]).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernelComplex_zero :
    transposeKernelComplex (0 : BundleDistribution (I.prod J) (M × N) PKC KerC) = 0 :=
  (eq_transposeKernelComplex_iff.2 fun _ _ ↦ by rw [_root_.zero_apply, _root_.zero_apply]).symm

/-- A complex kernel is determined by its transposed kernel. -/
theorem transposeKernelComplex_injective :
    Function.Injective (transposeKernelComplex (I := I) (J := J) (F := F) (V := V) (G := G)
      (W := W)) := fun K K' h ↦
  sectionKernelOperatorComplex_injective <| ContinuousLinearMap.ext fun t ↦ by
    ext φ
    rw [← sectionKernelOperatorComplex_transposeKernelComplex_symm_apply_symm K, h,
      sectionKernelOperatorComplex_transposeKernelComplex_symm_apply_symm]

/-- **The support of the transposed kernel** is the swap of the support of the kernel: `(y, x)` lies
in the support of `Kᵗ` exactly when `(x, y)` lies in the support of `K`. -/
theorem dsupport_transposeKernelComplex (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    dsupport (transposeKernelComplex K) = Prod.swap ⁻¹' dsupport K := by
  -- Lying off the support is tested on products of tests supported near the two points, and the two
  -- identifications of tests preserve supports.
  ext ⟨y, x⟩
  rw [mem_preimage, Prod.swap_prod_mk, ← not_iff_not,
    notMem_dsupport_iff_forall_dualDensityProdComplex,
    notMem_dsupport_iff_forall_dualDensityProdComplex]
  constructor
  · rintro ⟨O₂, hO₂, O₁, hO₁, h⟩
    refine ⟨O₁, hO₁, O₂, hO₂, fun φ t hφ ht ↦ ?_⟩
    have := h (DualDensityTest.complexDoubleDualEquiv.symm t) (complexDualEquiv.symm φ)
      (by simpa only [ne_eq, ← DualDensityTest.complexDoubleDualEquiv_apply_eq_zero_iff,
        ContinuousLinearEquiv.apply_symm_apply] using ht)
      (by simpa only [ne_eq, ← complexDualEquiv_apply_eq_zero_iff,
        ContinuousLinearEquiv.apply_symm_apply] using hφ)
    simpa only [transposeKernelComplex_dualDensityProdComplex,
      ContinuousLinearEquiv.apply_symm_apply] using this
  · rintro ⟨O₁, hO₁, O₂, hO₂, h⟩
    refine ⟨O₂, hO₂, O₁, hO₁, fun ψ φ hψ hφ ↦ ?_⟩
    rw [transposeKernelComplex_dualDensityProdComplex]
    exact h _ _ (by simpa only [ne_eq, complexDualEquiv_apply_eq_zero_iff] using hφ)
      (by simpa only [ne_eq, DualDensityTest.complexDoubleDualEquiv_apply_eq_zero_iff] using hψ)

end TauCeti.BundleDistribution

/-! ### Density transposes of complex-linear operators -/

namespace ContinuousLinearMap.IsDensityTranspose

open TauCeti.BundleDistribution

section Kernel

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]
  {B : BundleTest J G W →L[ℂ] BundleTest I F V}
  {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W}

/-- **The kernel of a density transpose is the transposed kernel**, for complex bundles. Let `B` be
a complex-linear operator from the tests of `W` to those of `V` with a density transpose `B'`,
`∫ (B' φ) (t) = ∫ φ (B t)`, and let `C` be the complex-linear operator from the tests of
`Hom_ℂ(V, ℂ ⊗ |Λ|_M)` to those of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)` which reads as `B'` on real parts. The
complex Schwartz kernel of `C` is the transposed kernel of the complex Schwartz kernel of `B`. -/
theorem sectionSchwartzKernelDistributionComplex_eq_transposeKernelComplex
    (h : (B.restrictScalars ℝ).IsDensityTranspose B')
    {C : BundleTest I F' Vᵈ →L[ℂ] BundleTest J G' Wᵈ}
    (hC : ∀ φ, complexDualEquiv (C φ) = B' (complexDualEquiv φ)) :
    C.sectionSchwartzKernelDistributionComplex =
      transposeKernelComplex B.sectionSchwartzKernelDistributionComplex := by
  refine eq_transposeKernelComplex_iff.2 fun ψ φ ↦ ?_
  -- With `t` the test of `W` read from `ψ`, the two sides are the integrals of the real parts
  -- of the densities `(C φ) (t)` and `φ (B t)`.
  rw [sectionSchwartzKernelDistributionComplex_dualDensityProdComplex,
    sectionSchwartzKernelDistributionComplex_dualDensityProdComplex,
    BundleDistribution.ofSection_apply ((C φ).contMDiff.continuous.locallyIntegrableSection J),
    BundleDistribution.ofSection_apply
      ((B (DualDensityTest.complexDoubleDualEquiv ψ)).contMDiff.continuous.locallyIntegrableSection
        I)]
  have h' := isDensityTranspose_iff.1 h (complexDualEquiv φ)
    (DualDensityTest.complexDoubleDualEquiv ψ)
  simpa only [← hC, complexDualEquiv_apply_apply,
    DualDensityTest.realPart_apply_complexDoubleDualEquiv_apply, coe_restrictScalars'] using h'

end Kernel

section ComplexTranspose

variable {E' H' N : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]
  {B : BundleTest J G W →L[ℂ] BundleTest I F V}
  {B' : DualDensityTest I M F V →L[ℝ] DualDensityTest J N G W}

omit [FiniteDimensional ℂ F] [∀ x, ContinuousSMul ℂ (V x)] [∀ y, ContinuousSMul ℂ (W y)] in
/-- **A density transpose of a complex-linear operator is complex-linear** for the complex
structures of the dual-density tests, on which a complex number `c` acts by precomposition with the
fibrewise multiplication by `c`. -/
theorem apply_precompCLM_fiberSMulCLM (h : (B.restrictScalars ℝ).IsDensityTranspose B') (c : ℂ)
    (φ : DualDensityTest I M F V) :
    B' (precompCLM (contMDiff_fiberSMulCLM F V c) φ) =
      precompCLM (contMDiff_fiberSMulCLM G W c) (B' φ) := by
  refine BundleTest.ext_integralDensity fun t ↦ ?_
  have h' := isDensityTranspose_iff.1 h φ (c • t)
  simp only [coe_restrictScalars', map_smul, smul_apply_of_normedAlgebra] at h'
  rw [isDensityTranspose_iff.1 h]
  simpa only [precompCLM_apply, comp_apply, fiberSMulCLM_apply, coe_restrictScalars'] using h'.symm

/-- **The complex density transpose.** Let `B` be a complex-linear operator from the tests of `W` to
those of `V` whose underlying real-linear operator has a density transpose `B'`,
`∫ (B' φ) (t) = ∫ φ (B t)`. This is the same transpose as a complex-linear operator from the tests
of `Hom_ℂ(V, ℂ ⊗ |Λ|_M)` to those of `Hom_ℂ(W, ℂ ⊗ |Λ|_N)`: its value at `φ` has real part
`B' (Re φ)` (`ContinuousLinearMap.IsDensityTranspose.complexDualEquiv_complexTranspose`). -/
def complexTranspose (h : (B.restrictScalars ℝ).IsDensityTranspose B') :
    BundleTest I F' Vᵈ →L[ℂ] BundleTest J G' (ComplexDual J W) where
  toFun φ := complexDualEquiv.symm (B' (complexDualEquiv φ))
  map_add' φ φ' := by simp only [map_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ContinuousLinearEquiv.symm_apply_eq, complexDualEquiv_smul,
      complexDualEquiv_smul, h.apply_precompCLM_fiberSMulCLM,
      ContinuousLinearEquiv.apply_symm_apply]
  cont := complexDualEquiv.symm.continuous.comp (B'.continuous.comp complexDualEquiv.continuous)

omit [FiniteDimensional ℂ F] in
/-- The real part of the complex density transpose at `φ` is the density transpose at the real part
of `φ`. -/
@[simp]
theorem complexDualEquiv_complexTranspose (h : (B.restrictScalars ℝ).IsDensityTranspose B')
    (φ : BundleTest I F' Vᵈ) :
    complexDualEquiv (h.complexTranspose φ) = B' (complexDualEquiv φ) :=
  complexDualEquiv.apply_symm_apply _

/-- The complex Schwartz kernel of the complex density transpose of `B`
(`ContinuousLinearMap.IsDensityTranspose.complexTranspose`) is the transposed kernel of the complex
Schwartz kernel of `B`. -/
@[simp]
theorem sectionSchwartzKernelDistributionComplex_complexTranspose [MeasurableSpace E] [BorelSpace E]
    [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
    (h : (B.restrictScalars ℝ).IsDensityTranspose B') :
    h.complexTranspose.sectionSchwartzKernelDistributionComplex =
      transposeKernelComplex B.sectionSchwartzKernelDistributionComplex :=
  h.sectionSchwartzKernelDistributionComplex_eq_transposeKernelComplex
    h.complexDualEquiv_complexTranspose

end ComplexTranspose

end ContinuousLinearMap.IsDensityTranspose
