/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Support

/-!
# Complex Schwartz kernels of pseudodifferential operators between complex bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles of
finite rank over `M`, and let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator. It acts
on the bundle tests as a continuous *complex-linear* map
(`TauCeti.BundleTest.sectionPseudodifferentialComplexCLM`). By the Schwartz kernel theorem for
complex bundles it has a kernel `K_P` which is a distributional section of the complex bundle
`F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)` over `M × M`
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex`), with

`K_P (φ ⊗ s) = ∫ φ (P s)`

on the complex products `φ ⊗ s` of a dual-density test `φ` of `F` and a test `s` of `E`.

The kernel of the underlying real-linear operator
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistribution`) has coefficients in the larger
bundle `F ⊠ Hom_ℝ(E, |Λ|)`, which also contains the kernels of conjugate-linear operators. In the
complex bundle there are only kernels of complex-linear operators, and `P ↦ K_P` is complex-linear
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex_smul`) and injective
(`TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex_inj`).

The two kernels have the same support
(`TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistributionComplex`). So `K_P` is
properly supported, and it is supported on the diagonal when `P` is local, as differential operators
are. The smoothness of `K_P` is studied in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel.Complex.Smooth`.

## Main declarations

* `TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex`: the kernel `K_P`, with
  its values `sectionPseudodifferentialKernelDistributionComplex_dualDensityProdComplex` on
  products, which determine it (`eq_sectionPseudodifferentialKernelDistributionComplex_iff`). It is
  linear in `P` (`sectionPseudodifferentialKernelDistributionComplex_add`,
  `sectionPseudodifferentialKernelDistributionComplex_sub`,
  `sectionPseudodifferentialKernelDistributionComplex_smul`).
* `TauCeti.BundleTest.sectionPseudodifferentialKernelDistributionComplex_smul_comp_smul`: the kernel
  of `f P g` is `K_P` multiplied by `(x, y) ↦ f x * g y`.
* `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistributionComplex`: the complex
  kernel has the support of the real one.
* `TauCeti.BundleTest.dsupport_sectionPseudodifferentialKernelDistributionComplex_subset_diagonal`:
  the kernel of a local operator is supported on the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 and §6.3 (the Schwartz kernel theorem, with coefficients in vector bundles
  and densities).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (Definition 18.1.20, pseudodifferential operators on sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

open BundleTest BundleDistribution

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
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "I₀₂" => ModelWithCorners.prod 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
local notation "PKC" => ProjectiveTensor ℂ W (DensityBundle.ComplexDualModel V)

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]

namespace BundleTest

/-! ### The complex kernel -/

/-- The **complex Schwartz kernel** of a classical pseudodifferential operator `P : Γ(E) → Γ(F)`
between complex bundles: the distributional section of the complex bundle `F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)`
over `M × M` with the value `∫ φ (P s)` on the product `φ ⊗ s` of a dual-density test `φ` of `F` and
a test `s` of `E` (`sectionPseudodifferentialKernelDistributionComplex_dualDensityProdComplex`, in
`TauCeti.BundleTest`). -/
def sectionPseudodifferentialKernelDistributionComplex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    BundleDistribution I₀₂ (M × M) PKC (DensityBundle.KernelCoeffComplex I₀ F E) :=
  (sectionPseudodifferentialComplexCLM P hP).sectionSchwartzKernelDistributionComplex

/-- The complex kernel of `P` is the complex kernel of its action on bundle tests, so the API of
`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex` applies to it. -/
theorem
    sectionPseudodifferentialKernelDistributionComplex_eq_sectionSchwartzKernelDistributionComplex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    sectionPseudodifferentialKernelDistributionComplex hP =
      (sectionPseudodifferentialComplexCLM P hP).sectionSchwartzKernelDistributionComplex :=
  (rfl)

/-- The defining property of the complex kernel of `P`: on the complex product `φ ⊗ s` it is the
distributional section `P s` evaluated on `φ`. -/
@[simp]
theorem sectionPseudodifferentialKernelDistributionComplex_dualDensityProdComplex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (φ : DualDensityTest I₀ M W F)
    (s : BundleTest I₀ V E) :
    sectionPseudodifferentialKernelDistributionComplex hP (φ.dualDensityProdComplex s) =
      ofSection I₀ W (⇑(sectionPseudodifferentialComplexCLM P hP s)) φ :=
  ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_dualDensityProdComplex _ φ s

/-- A distributional section of `F ⊠ Hom_ℂ(E, ℂ ⊗ |Λ|)` is the complex kernel of `P` exactly when it
takes the value `∫ φ (P s)` on every complex product `φ ⊗ s`. -/
theorem eq_sectionPseudodifferentialKernelDistributionComplex_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {K : BundleDistribution I₀₂ (M × M) PKC (DensityBundle.KernelCoeffComplex I₀ F E)} :
    K = sectionPseudodifferentialKernelDistributionComplex hP ↔
      ∀ φ s, K (φ.dualDensityProdComplex s) =
        ofSection I₀ W (⇑(sectionPseudodifferentialComplexCLM P hP s)) φ :=
  ContinuousLinearMap.eq_sectionSchwartzKernelDistributionComplex_iff

/-- **The complex kernel determines the operator.** Two classical pseudodifferential operators,
taken at any orders, have the same complex kernel exactly when they are equal. In particular the
complex kernel of `P` does not depend on the order at which `P` is taken. -/
theorem sectionPseudodifferentialKernelDistributionComplex_inj {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernelDistributionComplex hP =
      sectionPseudodifferentialKernelDistributionComplex hQ ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1.eq_of_comp_toSection_eq
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1
      (LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦ ?_)
    have hx := sectionPseudodifferentialComplexCLM_apply hP s x
    rw [ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_injective h,
      sectionPseudodifferentialComplexCLM_apply] at hx
    simpa [toSection_eq_val] using hx.symm
  · subst h
    refine (eq_sectionPseudodifferentialKernelDistributionComplex_iff hQ).2 fun φ s ↦ ?_
    rw [sectionPseudodifferentialKernelDistributionComplex_dualDensityProdComplex]
    congr 2
    ext
    simp

/-- The complex kernel is additive in the operator, at any orders. -/
theorem sectionPseudodifferentialKernelDistributionComplex_add {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P + Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernelDistributionComplex hPQ =
      sectionPseudodifferentialKernelDistributionComplex hP +
        sectionPseudodifferentialKernelDistributionComplex hQ := by
  simp only [sectionPseudodifferentialKernelDistributionComplex,
    sectionPseudodifferentialComplexCLM_add hP hQ hPQ,
    ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_add]

/-- The complex kernel of a difference of operators is the difference of their kernels, at any
orders. -/
theorem sectionPseudodifferentialKernelDistributionComplex_sub {m' m'' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hPQ : P - Q ∈ sectionClassicalPseudodifferentialOperators m'') :
    sectionPseudodifferentialKernelDistributionComplex hPQ =
      sectionPseudodifferentialKernelDistributionComplex hP -
        sectionPseudodifferentialKernelDistributionComplex hQ := by
  simp only [sectionPseudodifferentialKernelDistributionComplex,
    sectionPseudodifferentialComplexCLM_sub hP hQ hPQ,
    ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_sub]

/-- **The complex kernel is complex-homogeneous in the operator**, at any orders: the kernel of
`c P` is `c K_P`, for the multiplication of distributional sections of a complex bundle by complex
numbers (`TauCeti.BundleDistribution.constSMulCLM`). -/
theorem sectionPseudodifferentialKernelDistributionComplex_smul (c : ℂ) {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hcP : c • P ∈ sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernelDistributionComplex hcP =
      constSMulCLM c (sectionPseudodifferentialKernelDistributionComplex hP) := by
  simp only [sectionPseudodifferentialKernelDistributionComplex,
    sectionPseudodifferentialComplexCLM_smul c hP hcP,
    ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_smul]

/-- The complex kernel of the zero operator is zero. -/
@[simp]
theorem sectionPseudodifferentialKernelDistributionComplex_zero
    (h : (0 : Cₛ^∞⟮I₀; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators m := zero_mem _) :
    sectionPseudodifferentialKernelDistributionComplex h = 0 := by
  rw [sectionPseudodifferentialKernelDistributionComplex, sectionPseudodifferentialComplexCLM_zero,
    ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_zero]

/-- **The complex kernel of the identity**, at any order, is the delta section along the diagonal:
on `φ ⊗ s` it is the pairing `∫ φ (s)` of `φ` with the values of `s` on the diagonal. -/
theorem sectionPseudodifferentialKernelDistributionComplex_id_dualDensityProdComplex
    (h : (LinearMap.id : Cₛ^∞⟮I₀; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I₀; V, E⟯) ∈
      sectionClassicalPseudodifferentialOperators m)
    (φ : DualDensityTest I₀ M V E) (s : BundleTest I₀ V E) :
    sectionPseudodifferentialKernelDistributionComplex h (φ.dualDensityProdComplex s) =
      ofSection I₀ V (⇑s) φ := by
  rw [sectionPseudodifferentialKernelDistributionComplex_dualDensityProdComplex,
    sectionPseudodifferentialComplexCLM_id, ContinuousLinearMap.id_apply]

/-! ### Comparison with the kernel of the underlying real-linear operator -/

omit [∀ x, ContinuousSMul ℂ (E x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] in
/-- The kernel of the underlying real-linear operator is the Schwartz kernel of the complex-linear
action on bundle tests, taken as a real-linear map. -/
private theorem sectionSchwartzKernelDistribution_restrictScalars_complexCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ((sectionPseudodifferentialComplexCLM P hP).restrictScalars
      ℝ).sectionSchwartzKernelDistribution = sectionPseudodifferentialKernelDistribution hP := by
  rw [restrictScalars_sectionPseudodifferentialComplexCLM,
    sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution]

/-- The complex kernel of `P` on a test `τ` is half the kernel of the underlying real-linear
operator on the image of `τ` in the tests of the real coefficient bundle
(`TauCeti.BundleTest.ofKernelCoeffComplexCLM`). -/
theorem sectionPseudodifferentialKernelDistributionComplex_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (τ : DualDensityTest I₀₂ (M × M) PKC (DensityBundle.KernelCoeffComplex I₀ F E)) :
    sectionPseudodifferentialKernelDistributionComplex hP τ =
      2⁻¹ * sectionPseudodifferentialKernelDistribution hP
        (ofKernelCoeffComplexCLM I₀ I₀ W F V E τ) := by
  rw [← sectionSchwartzKernelDistribution_restrictScalars_complexCLM hP]
  exact ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_apply _ τ

/-- The real kernel (`TauCeti.BundleDistribution.realKernelCLM`) of the complex kernel of `P` is the
kernel of the real-linear operator underlying `P`. -/
@[simp]
theorem realKernelCLM_sectionPseudodifferentialKernelDistributionComplex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    realKernelCLM I₀ I₀ W F V E (sectionPseudodifferentialKernelDistributionComplex hP) =
      sectionPseudodifferentialKernelDistribution hP := by
  rw [← sectionSchwartzKernelDistribution_restrictScalars_complexCLM hP]
  exact ContinuousLinearMap.realKernelCLM_sectionSchwartzKernelDistributionComplex _

/-- **The complex kernel has the support of the Schwartz kernel**
`TauCeti.BundleTest.sectionPseudodifferentialKernel` of the underlying real-linear operator. So it
has proper support
(`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_univ_prod`,
`TauCeti.BundleTest.isCompact_dsupport_sectionPseudodifferentialKernel_inter_prod_univ`). -/
@[simp]
theorem dsupport_sectionPseudodifferentialKernelDistributionComplex
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    dsupport (sectionPseudodifferentialKernelDistributionComplex hP) =
      dsupport (sectionPseudodifferentialKernel hP) := by
  rw [← dsupport_realKernelCLM, realKernelCLM_sectionPseudodifferentialKernelDistributionComplex,
    dsupport_sectionPseudodifferentialKernelDistribution]

/-- **The complex kernel of a local operator is supported on the diagonal.** If `P` is local, as
differential operators are, so that `P s` vanishes at every point near which `s` vanishes, then the
complex kernel of `P` vanishes on the tests supported off the diagonal of `M × M`. -/
theorem dsupport_sectionPseudodifferentialKernelDistributionComplex_subset_diagonal
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hloc : ∀ (s : Cₛ^∞⟮I₀; V, E⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0) :
    dsupport (sectionPseudodifferentialKernelDistributionComplex hP) ⊆ diagonal M := by
  rw [dsupport_sectionPseudodifferentialKernelDistributionComplex]
  exact dsupport_sectionPseudodifferentialKernel_subset_diagonal hP hloc

/-- **The complex kernel of a cut-off operator.** The complex kernel of `f P g`, for smooth real
functions `f` and `g`, is the complex kernel of `P` multiplied by `(x, y) ↦ f x * g y`. -/
theorem sectionPseudodifferentialKernelDistributionComplex_smul_comp_smul
    {f g : C^∞⟮I₀, M; ℝ⟯} {m' : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ContMDiffMap.ofReal f • (P ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id)) ∈
      sectionClassicalPseudodifferentialOperators m') :
    sectionPseudodifferentialKernelDistributionComplex hQ =
      smulLeftDualCLM (f.mulProd g) (sectionPseudodifferentialKernelDistributionComplex hP) :=
  ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_eq_smulLeftDualCLM_mulProd <| by
    rw [restrictScalars_sectionPseudodifferentialComplexCLM,
      restrictScalars_sectionPseudodifferentialComplexCLM,
      sectionPseudodifferentialCLM_smul_comp_smul hP]

end BundleTest

end TauCeti
