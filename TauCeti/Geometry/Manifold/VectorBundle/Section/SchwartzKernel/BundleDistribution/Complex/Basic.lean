/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.DualDensityProd
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.KernelOperator

/-!
# The Schwartz kernel theorem for distributional sections of complex bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional real
models, and let `V → M` and `W → N` be finite-rank smooth complex vector bundles. The **Schwartz
kernel theorem** says that the continuous complex-linear maps `A` from the tests of `W` to the
distributional sections of `V` correspond to the distributional sections `K` of the complex bundle

`V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`

over `M × N` (`TauCeti.DensityBundle.KernelCoeffComplex`) by `K (φ ⊗ t) = ⟨A t, φ⟩`, for all tests
`t` of `W` and dual-density tests `φ` of `V`. Here `φ ⊗ t`
(`TauCeti.BundleTest.dualDensityProdComplex`) is the real part of the product of the complex-linear
density-valued form with real part `φ` and the test `t`.

Distributional sections are real-linear functionals on tests with values in the dual densities, for
real and for complex bundles alike. The multiple `c u` of a distributional section `u` of a complex
bundle by a complex number `c` is `τ ↦ u (τ ∘ c)` (`TauCeti.BundleDistribution.constSMulCLM`), so
`A` is complex-linear when `A (c t) = c (A t)` for this multiple. It is enough to ask this for
`c = i`. The same operators, as real-linear maps, have kernels in the larger real bundle
`V ⊠ Hom_ℝ(W, |Λ|_N)` (`ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProd`), and the
complex-linear operators are exactly those with a kernel in the complex bundle
(`ContinuousLinearMap.exists_sectionKernelOperatorComplex_eq_iff`).

The complex kernel is obtained from the real kernel `K₀` by restricting `K₀ / 2` to the tests of the
complex coefficient bundle, which are tests of the real one through the quotient map between the two
bundles (`TauCeti.BundleTest.ofKernelCoeffComplexCLM`). The factor `1 / 2` appears because `φ ⊗ t`
restricts to the sum of the two real products `φ ⊗ t` and `-(φ ∘ i) ⊗ (i t)`, on which `K₀` takes
the same value when `A` is complex-linear.

## Main declarations

* `TauCeti.BundleDistribution.realKernelCLM`: the real kernel of a complex kernel, a distributional
  section of `V ⊠ Hom_ℝ(W, |Λ|_N)` with the same operator
  (`TauCeti.BundleDistribution.sectionKernelOperator_realKernelCLM`). The two kernels are obtained
  from each other by comparison maps of tests
  (`TauCeti.BundleDistribution.realKernelCLM_eq_smul_precompCompactConvergenceCLM`,
  `TauCeti.BundleDistribution.eq_smul_precompCompactConvergenceCLM_realKernelCLM`), which are
  actions of smooth bundle maps (`TauCeti.BundleDistribution.realKernelCLM_eq_smul_mapCLM`,
  `TauCeti.BundleDistribution.eq_smul_mapCLM_realKernelCLM`).
* `TauCeti.BundleDistribution.sectionKernelOperatorComplex`: the operator with a given kernel. It is
  complex-linear (`TauCeti.BundleDistribution.sectionKernelOperatorComplex_apply_smul`) and depends
  complex-linearly on the kernel
  (`TauCeti.BundleDistribution.sectionKernelOperatorComplex_constSMulCLM`).
* `TauCeti.BundleDistribution.dsupport_sectionKernelOperatorComplex_subset`: the support of an
  output in terms of the supports of the kernel and of the input.
* `ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProdComplex`: the **Schwartz kernel
  theorem**, with its operator form
  `ContinuousLinearMap.existsUnique_sectionKernelOperatorComplex_eq`, also for weakly continuous
  operators (`LinearMap.existsUnique_sectionKernelOperatorComplex_eq`).
* `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex`: the kernel of a continuous
  complex-linear map between bundle tests. It depends complex-linearly on the map
  (`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_add`,
  `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_sub`,
  `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_smul`) and determines it
  (`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_injective`). Its real kernel is the
  kernel of the underlying real-linear map
  (`ContinuousLinearMap.realKernelCLM_sectionSchwartzKernelDistributionComplex`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed.,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (distributions on manifolds
  and sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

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

namespace TauCeti.BundleDistribution

/-! ### The real kernel of a complex kernel -/

variable (I J F V G W) in
/-- **The real kernel of a complex kernel.** An operator with a complex Schwartz kernel `K`, a
distributional section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`, is also a real-linear operator between the
underlying real bundles, and its real Schwartz kernel is this distributional section of
`V ⊠ Hom_ℝ(W, |Λ|_N)` (`TauCeti.BundleDistribution.realKernelCLM_dualDensityProd`). -/
def realKernelCLM :
    BundleDistribution (I.prod J) (M × N) PKC KerC →L[ℝ]
      BundleDistribution (I.prod J) (M × N) PK KerB :=
  (2 : ℝ) • (toKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The real kernel of `K` is `2 K` composed with the comparison map of tests
`TauCeti.BundleTest.toKernelCoeffComplexCLM`. -/
theorem realKernelCLM_apply (K : BundleDistribution (I.prod J) (M × N) PKC KerC)
    (τ : DualDensityTest (I.prod J) (M × N) PK KerB) :
    realKernelCLM I J F V G W K τ = 2 * K (toKernelCoeffComplexCLM I J F V G W τ) := by
  rw [realKernelCLM, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, smul_eq_mul]

/-- The real kernel of `K` takes the value `K (φ ⊗ t)` on the real product of the tests `φ` and
`t`. -/
@[simp]
theorem realKernelCLM_dualDensityProd (K : BundleDistribution (I.prod J) (M × N) PKC KerC)
    (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    realKernelCLM I J F V G W K (φ.dualDensityProd t) = K (φ.dualDensityProdComplex t) := by
  rw [realKernelCLM_apply, dualDensityProdComplex_eq_smul, map_smul, smul_eq_mul]

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The real kernel of `K` is twice `K` composed with the comparison map of tests
`TauCeti.BundleTest.toKernelCoeffComplexCLM`. -/
theorem realKernelCLM_eq_smul_precompCompactConvergenceCLM
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    realKernelCLM I J F V G W K =
      (2 : ℝ) • (toKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ K :=
  (rfl)

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- A complex kernel is half its real kernel composed with the comparison map of tests
`TauCeti.BundleTest.ofKernelCoeffComplexCLM`. -/
theorem eq_smul_precompCompactConvergenceCLM_realKernelCLM
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    K = (2⁻¹ : ℝ) • (ofKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ
      (realKernelCLM I J F V G W K) := by
  ext τ
  rw [_root_.smul_apply, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    realKernelCLM_apply, toKernelCoeffComplexCLM_ofKernelCoeffComplexCLM, smul_eq_mul,
    inv_mul_cancel_left₀ two_ne_zero]

section BundleMap

variable [I.Boundaryless] [T2Space M] [J.Boundaryless] [T2Space N] [LindelofSpace (M × N)]

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The real kernel of `K` is twice the image of `K` under the smooth bundle map
`TauCeti.DensityBundle.kernelCoeffOfComplexCLM` from the complex to the real coefficient bundle. -/
theorem realKernelCLM_eq_smul_mapCLM (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    realKernelCLM I J F V G W K =
      (2 : ℝ) • mapCLM (I := I.prod J) (F := PKC) (V := KerC) (G := PK) (W := KerB)
        (A := kernelCoeffOfComplexCLM J V W)
        ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffOfComplexCLM) K := by
  rw [realKernelCLM_eq_smul_precompCompactConvergenceCLM, toKernelCoeffComplexCLM_eq_precompCLM]
  congr 1
  ext τ
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, mapCLM_apply]

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- A complex kernel is half the image of its real kernel under the quotient map
`TauCeti.DensityBundle.kernelCoeffToComplexCLM` from the real to the complex coefficient bundle. -/
theorem eq_smul_mapCLM_realKernelCLM (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    K = (2⁻¹ : ℝ) • mapCLM (I := I.prod J) (F := PK) (V := KerB) (G := PKC) (W := KerC)
      (A := kernelCoeffToComplexCLM J V W)
      ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffToComplexCLM)
      (realKernelCLM I J F V G W K) := by
  conv_lhs => rw [eq_smul_precompCompactConvergenceCLM_realKernelCLM K,
    ofKernelCoeffComplexCLM_eq_precompCLM]
  congr 1
  ext τ
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, mapCLM_apply]

end BundleMap

/-! ### The operator with a given kernel -/

section Operator

variable [T2Space N] [LindelofSpace N]

variable (I J F V G W) in
/-- **The operator with a complex Schwartz kernel.** A distributional section `K` of the complex
bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N` defines the continuous linear map from the tests of
`W` to the distributional sections of `V` sending `t` to the distributional section `φ ↦ K (φ ⊗ t)`
(`TauCeti.BundleTest.dualDensityProdComplex`). It is complex-linear
(`TauCeti.BundleDistribution.sectionKernelOperatorComplex_apply_smul`). -/
def sectionKernelOperatorComplex :
    BundleDistribution (I.prod J) (M × N) PKC KerC →ₗ[ℝ]
      BundleTest J G W →L[ℝ] BundleDistribution I M F V :=
  sectionKernelOperatorCLM ∘ₗ (realKernelCLM I J F V G W).toLinearMap

/-- The operator with kernel `K` pairs the test `t` with the dual-density test `φ` to
`K (φ ⊗ t)`. -/
@[simp]
theorem sectionKernelOperatorComplex_apply (K : BundleDistribution (I.prod J) (M × N) PKC KerC)
    (t : BundleTest J G W) (φ : DualDensityTest I M F V) :
    sectionKernelOperatorComplex I J F V G W K t φ = K (φ.dualDensityProdComplex t) := by
  rw [sectionKernelOperatorComplex, LinearMap.comp_apply, sectionKernelOperatorCLM_apply,
    ContinuousLinearMap.coe_coe, realKernelCLM_dualDensityProd]

/-- **A complex kernel and its real kernel have the same operator.** -/
theorem sectionKernelOperator_realKernelCLM (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    sectionKernelOperator (realKernelCLM I J F V G W K) =
      (sectionKernelOperatorComplex I J F V G W K).toLinearMap :=
  sectionKernelOperator_eq_iff.2 fun φ t ↦ by
    rw [realKernelCLM_dualDensityProd, ContinuousLinearMap.coe_coe,
      sectionKernelOperatorComplex_apply]

/-- The operator with kernel `K` is the continuous linear map `A` exactly when
`K (φ ⊗ t) = ⟨A t, φ⟩` for all tests `t` of `W` and dual-density tests `φ` of `V`. -/
theorem sectionKernelOperatorComplex_eq_iff
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC}
    {A : BundleTest J G W →L[ℝ] BundleDistribution I M F V} :
    sectionKernelOperatorComplex I J F V G W K = A ↔
      ∀ φ t, K (φ.dualDensityProdComplex t) = A t φ := by
  refine ⟨fun h φ t ↦ by rw [← h, sectionKernelOperatorComplex_apply], fun h ↦ ?_⟩
  ext t φ
  rw [sectionKernelOperatorComplex_apply, h]

/-- **The operator with a complex Schwartz kernel is complex-linear.** -/
@[simp]
theorem sectionKernelOperatorComplex_apply_smul (K : BundleDistribution (I.prod J) (M × N) PKC KerC)
    (c : ℂ) (t : BundleTest J G W) :
    sectionKernelOperatorComplex I J F V G W K (c • t) =
      constSMulCLM c (sectionKernelOperatorComplex I J F V G W K t) := by
  ext φ
  rw [sectionKernelOperatorComplex_apply, constSMulCLM_apply, sectionKernelOperatorComplex_apply,
    dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM]

/-- **The operator depends complex-linearly on its kernel**: the operator with kernel `c K` is `c`
times the operator with kernel `K`. -/
@[simp]
theorem sectionKernelOperatorComplex_constSMulCLM (c : ℂ)
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    sectionKernelOperatorComplex I J F V G W (constSMulCLM c K) =
      constSMulCLM c ∘L sectionKernelOperatorComplex I J F V G W K := by
  refine sectionKernelOperatorComplex_eq_iff.2 fun φ t ↦ ?_
  rw [constSMulCLM_apply, precompCLM_fiberSMulCLM_dualDensityProdComplex,
    ContinuousLinearMap.comp_apply, constSMulCLM_apply, sectionKernelOperatorComplex_apply]

/-- The complex-linear functional with real part `K` pairs the product `φ ⊗ t` to the value at `φ`
of the complex-linear functional with real part `A t`, for the operator `A` with kernel `K`. -/
theorem extendComplexCLM_dualDensityProdComplex
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    extendComplexCLM K (φ.dualDensityProdComplex t) =
      extendComplexCLM (sectionKernelOperatorComplex I J F V G W K t) φ := by
  rw [extendComplexCLM_apply, extendComplexCLM_apply,
    precompCLM_fiberSMulCLM_dualDensityProdComplex, sectionKernelOperatorComplex_apply,
    sectionKernelOperatorComplex_apply]

/-- **The support of an output.** For the operator `A` with kernel `K`, the distributional section
`A t` is supported in the points `x` with `(x, y)` in the support of `K` for some `y` in the support
of `t`. -/
theorem dsupport_sectionKernelOperatorComplex_subset [T2Space M]
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (t : BundleTest J G W) :
    dsupport (sectionKernelOperatorComplex I J F V G W K t) ⊆
      Prod.fst '' (dsupport K ∩ univ ×ˢ closure {y | t y ≠ 0}) :=
  dsupport_subset_image_fst_of_tsupport_subset t.isCompact_tsupport
    (fun φ ↦ tsupport_dualDensityProdComplex_subset φ t)
    fun φ ↦ sectionKernelOperatorComplex_apply K t φ

end Operator

end TauCeti.BundleDistribution

open TauCeti.BundleDistribution

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-! ### The kernel theorem -/

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless] [SigmaCompactSpace N]
  [T2Space N] in
/-- Half of a real kernel, read on the complex products of tests, represents the same operator when
the operator is complex-linear. -/
private theorem two_inv_smul_apply_dualDensityProdComplex
    {K₀ : BundleDistribution (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ))
      (KernelCoeff J V W)}
    {A : BundleTest J G W → BundleDistribution I M F V}
    (hK₀ : ∀ φ t, K₀ (φ.dualDensityProd t) = A t φ)
    (hA : ∀ t, A (Complex.I • t) = constSMulCLM Complex.I (A t)) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    ((2⁻¹ : ℝ) • (ofKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ K₀)
      (φ.dualDensityProdComplex t) = A t φ := by
  have h : K₀ (ofKernelCoeffComplexCLM I J F V G W (φ.dualDensityProdComplex t)) = 2 * A t φ := by
    simp [ofKernelCoeffComplexCLM_dualDensityProdComplex, hK₀, hA, precompCLM_I_precompCLM_I,
      two_mul]
  rw [_root_.smul_apply, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, h]
  simp

/-- Two distributional sections of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` agree once they agree on every product
`φ ⊗ t`. -/
theorem TauCeti.BundleDistribution.ext_dualDensityProdComplex
    {K K' : BundleDistribution (I.prod J) (M × N) PKC KerC}
    (h : ∀ (φ : DualDensityTest I M F V) (t : BundleTest J G W),
      K (φ.dualDensityProdComplex t) = K' (φ.dualDensityProdComplex t)) : K = K' :=
  (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective <|
    BundleTest.ext_dualDensityProdComplex h

/-- **The Schwartz kernel theorem for distributional sections of complex bundles.** Let `A` be a
continuous complex-linear map from the tests of the complex bundle `W` over `N` to the
distributional sections of the complex bundle `V` over `M`. Then there is exactly one distributional
section `K` of the complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N` with `K (φ ⊗ t) = ⟨A t, φ⟩`
for all dual-density tests `φ` of `V` and tests `t` of `W`. Complex linearity of the real-linear map
`A` is the condition `A (i t) = i (A t)`. -/
theorem ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProdComplex
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V)
    (hA : ∀ t, A (Complex.I • t) = constSMulCLM Complex.I (A t)) :
    ∃! K : BundleDistribution (I.prod J) (M × N) PKC KerC,
      ∀ φ t, K (φ.dualDensityProdComplex t) = A t φ := by
  obtain ⟨K₀, hK₀, -⟩ := A.existsUnique_schwartzKernel_dualDensityProd
  have h := two_inv_smul_apply_dualDensityProdComplex hK₀ hA
  exact ⟨_, h, fun K hK ↦ BundleDistribution.ext_dualDensityProdComplex fun φ t ↦
    (hK φ t).trans (h φ t).symm⟩

/-- A complex Schwartz kernel is determined by its operator. -/
theorem TauCeti.BundleDistribution.sectionKernelOperatorComplex_injective :
    Function.Injective (sectionKernelOperatorComplex I J F V G W) :=
  fun K K' h ↦ BundleDistribution.ext_dualDensityProdComplex fun φ t ↦ by
    rw [← sectionKernelOperatorComplex_apply, h, sectionKernelOperatorComplex_apply]

/-- **The Schwartz kernel theorem for complex bundles, operator form.** Every continuous
complex-linear map `A` from the tests of `W` to the distributional sections of `V` is the operator
with exactly one Schwartz kernel, a distributional section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`. -/
theorem ContinuousLinearMap.existsUnique_sectionKernelOperatorComplex_eq
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V)
    (hA : ∀ t, A (Complex.I • t) = constSMulCLM Complex.I (A t)) :
    ∃! K, sectionKernelOperatorComplex I J F V G W K = A := by
  simpa only [sectionKernelOperatorComplex_eq_iff] using
    A.existsUnique_schwartzKernel_dualDensityProdComplex hA

/-- **The Schwartz kernel theorem for complex bundles, weakly continuous operators.** A
complex-linear map `A` from the tests of `W` to the distributional sections of `V` which is
continuous for the weak topology of distributional sections, that is, with `t ↦ ⟨A t, φ⟩` continuous
for every dual-density test `φ` of `V`, is the operator with exactly one Schwartz kernel, a
distributional section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`. -/
theorem LinearMap.existsUnique_sectionKernelOperatorComplex_eq
    (A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) (hAc : ∀ φ, Continuous fun t ↦ A t φ)
    (hA : ∀ t, A (Complex.I • t) = constSMulCLM Complex.I (A t)) :
    ∃! K, (sectionKernelOperatorComplex I J F V G W K).toLinearMap = A := by
  -- By the real kernel theorem, `A` is continuous for the topology of compact convergence.
  obtain ⟨K₀, hK₀, -⟩ := A.existsUnique_sectionKernelOperator_eq hAc
  let A' : BundleTest J G W →L[ℝ] BundleDistribution I M F V :=
    ⟨A, hK₀ ▸ continuous_sectionKernelOperator K₀⟩
  have hA' : A'.toLinearMap = A := ContinuousLinearMap.coe_mk _ _
  simpa only [← hA', ContinuousLinearMap.coe_inj] using
    A'.existsUnique_sectionKernelOperatorComplex_eq hA

/-- **Schwartz kernels of complex-linear operators.** A continuous real-linear map `A` from the
tests of `W` to the distributional sections of `V` has a Schwartz kernel which is a distributional
section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` exactly when it is complex-linear. -/
theorem ContinuousLinearMap.exists_sectionKernelOperatorComplex_eq_iff
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V) :
    (∃ K, sectionKernelOperatorComplex I J F V G W K = A) ↔
      ∀ t, A (Complex.I • t) = constSMulCLM Complex.I (A t) :=
  ⟨fun ⟨K, hK⟩ t ↦ hK ▸ sectionKernelOperatorComplex_apply_smul K Complex.I t,
    fun hA ↦ (A.existsUnique_sectionKernelOperatorComplex_eq hA).exists⟩

/-! ### The kernel of a complex-linear operator between bundle tests -/

namespace ContinuousLinearMap

variable [MeasurableSpace E] [BorelSpace E]

/-- The **Schwartz kernel** of a continuous complex-linear map `B` from the tests of the complex
bundle `W` over `N` to the tests of the complex bundle `V` over `M`, as a distributional section of
the complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N`: the distributional section taking the
value `∫ φ (B t)` on every product `φ ⊗ t`
(`ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_dualDensityProdComplex`). -/
def sectionSchwartzKernelDistributionComplex (B : BundleTest J G W →L[ℂ] BundleTest I F V) :
    BundleDistribution (I.prod J) (M × N) PKC KerC :=
  (2⁻¹ : ℝ) • (ofKernelCoeffComplexCLM I J F V G W).precompCompactConvergenceCLM ℝ
    (B.restrictScalars ℝ).sectionSchwartzKernelDistribution

/-- The kernel of `B` on a test `τ` of the complex coefficient bundle is half the real kernel of `B`
on the image of `τ` in the tests of the real coefficient bundle
(`TauCeti.BundleTest.ofKernelCoeffComplexCLM`). -/
theorem sectionSchwartzKernelDistributionComplex_apply
    (B : BundleTest J G W →L[ℂ] BundleTest I F V)
    (τ : DualDensityTest (I.prod J) (M × N) PKC KerC) :
    B.sectionSchwartzKernelDistributionComplex τ =
      2⁻¹ * (B.restrictScalars ℝ).sectionSchwartzKernelDistribution
        (ofKernelCoeffComplexCLM I J F V G W τ) := by
  rw [sectionSchwartzKernelDistributionComplex, _root_.smul_apply,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, smul_eq_mul]

/-- The defining property of the kernel of `B`: on the product `φ ⊗ t` it is the distributional
section `B t` evaluated on `φ`. -/
@[simp]
theorem sectionSchwartzKernelDistributionComplex_dualDensityProdComplex
    (B : BundleTest J G W →L[ℂ] BundleTest I F V) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    B.sectionSchwartzKernelDistributionComplex (φ.dualDensityProdComplex t) =
      ofSection I F (⇑(B t)) φ :=
  two_inv_smul_apply_dualDensityProdComplex (A := fun t ↦ ofSection I F (⇑(B t)))
    (sectionSchwartzKernelDistribution_dualDensityProd (B.restrictScalars ℝ))
    (fun t ↦ by rw [map_smul, ofSection_coe_smul])
    φ t

/-- A distributional section of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` is the kernel of `B` exactly when it takes
the value `∫ φ (B t)` on every product `φ ⊗ t`. -/
theorem eq_sectionSchwartzKernelDistributionComplex_iff
    {B : BundleTest J G W →L[ℂ] BundleTest I F V}
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} :
    K = B.sectionSchwartzKernelDistributionComplex ↔
      ∀ φ t, K (φ.dualDensityProdComplex t) = ofSection I F (⇑(B t)) φ :=
  ⟨fun h φ t ↦ by rw [h, sectionSchwartzKernelDistributionComplex_dualDensityProdComplex],
    fun h ↦ BundleDistribution.ext_dualDensityProdComplex fun φ t ↦ by
      rw [h, sectionSchwartzKernelDistributionComplex_dualDensityProdComplex]⟩

/-- The kernel of a sum of operators is the sum of their kernels. -/
theorem sectionSchwartzKernelDistributionComplex_add
    (B B' : BundleTest J G W →L[ℂ] BundleTest I F V) :
    (B + B').sectionSchwartzKernelDistributionComplex =
      B.sectionSchwartzKernelDistributionComplex + B'.sectionSchwartzKernelDistributionComplex :=
  (eq_sectionSchwartzKernelDistributionComplex_iff.2 fun _ _ ↦ by simp).symm

/-- The kernel of a difference of operators is the difference of their kernels. -/
theorem sectionSchwartzKernelDistributionComplex_sub
    (B B' : BundleTest J G W →L[ℂ] BundleTest I F V) :
    (B - B').sectionSchwartzKernelDistributionComplex =
      B.sectionSchwartzKernelDistributionComplex - B'.sectionSchwartzKernelDistributionComplex :=
  eq_sub_of_add_eq (by rw [← sectionSchwartzKernelDistributionComplex_add, sub_add_cancel])

/-- The kernel of the multiple `c B` of an operator by a complex number `c` is the multiple of the
kernel of `B` by `c` (`TauCeti.BundleDistribution.constSMulCLM`). -/
theorem sectionSchwartzKernelDistributionComplex_smul (c : ℂ)
    (B : BundleTest J G W →L[ℂ] BundleTest I F V) :
    (c • B).sectionSchwartzKernelDistributionComplex =
      constSMulCLM c B.sectionSchwartzKernelDistributionComplex :=
  (eq_sectionSchwartzKernelDistributionComplex_iff.2 fun φ t ↦ by
    rw [constSMulCLM_apply, precompCLM_fiberSMulCLM_dualDensityProdComplex,
      sectionSchwartzKernelDistributionComplex_dualDensityProdComplex, _root_.smul_apply,
      ofSection_coe_smul, constSMulCLM_apply]).symm

/-- The kernel of the zero operator is zero. -/
@[simp]
theorem sectionSchwartzKernelDistributionComplex_zero :
    (0 : BundleTest J G W →L[ℂ] BundleTest I F V).sectionSchwartzKernelDistributionComplex = 0 := by
  simpa using sectionSchwartzKernelDistributionComplex_smul 0
    (0 : BundleTest J G W →L[ℂ] BundleTest I F V)

/-- The operator with the Schwartz kernel of `B` sends `t` to the distributional section `B t`. -/
@[simp]
theorem sectionKernelOperatorComplex_sectionSchwartzKernelDistributionComplex_apply
    (B : BundleTest J G W →L[ℂ] BundleTest I F V) (t : BundleTest J G W) :
    sectionKernelOperatorComplex I J F V G W B.sectionSchwartzKernelDistributionComplex t =
      ofSection I F (⇑(B t)) := by
  ext φ
  rw [sectionKernelOperatorComplex_apply,
    sectionSchwartzKernelDistributionComplex_dualDensityProdComplex]

/-- The real kernel of the complex Schwartz kernel of a complex-linear map `B` between bundle tests
is the Schwartz kernel of `B` as a real-linear map. -/
@[simp]
theorem realKernelCLM_sectionSchwartzKernelDistributionComplex
    (B : BundleTest J G W →L[ℂ] BundleTest I F V) :
    realKernelCLM I J F V G W B.sectionSchwartzKernelDistributionComplex =
      (B.restrictScalars ℝ).sectionSchwartzKernelDistribution := by
  refine sectionKernelOperator_injective (LinearMap.ext fun t ↦ ?_)
  rw [sectionKernelOperator_realKernelCLM, ContinuousLinearMap.coe_coe,
    sectionKernelOperatorComplex_sectionSchwartzKernelDistributionComplex_apply,
    sectionKernelOperator_sectionSchwartzKernelDistribution_apply, coe_restrictScalars']

/-- **The complex kernel determines the operator.** Two continuous complex-linear maps between
bundle tests with the same complex Schwartz kernel are equal. -/
theorem sectionSchwartzKernelDistributionComplex_injective :
    Function.Injective fun B : BundleTest J G W →L[ℂ] BundleTest I F V ↦
      B.sectionSchwartzKernelDistributionComplex := by
  intro B B' (h : B.sectionSchwartzKernelDistributionComplex =
    B'.sectionSchwartzKernelDistributionComplex)
  refine ContinuousLinearMap.ext fun t ↦ BundleTest.ext <| congrFun <|
    ofSection_injective_of_continuous (I := I) (B t).contMDiff.continuous
      (B' t).contMDiff.continuous ?_
  ext φ
  refine (sectionSchwartzKernelDistributionComplex_dualDensityProdComplex B φ t).symm.trans ?_
  rw [h]
  exact sectionSchwartzKernelDistributionComplex_dualDensityProdComplex B' φ t

end ContinuousLinearMap
