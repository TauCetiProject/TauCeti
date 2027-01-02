/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.DualExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution

/-!
# Products of tests of complex bundles as tests of the kernel coefficient bundle

Let `V → M` and `W → N` be smooth complex vector bundles. The distributional sections of the complex
bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N` (`TauCeti.DensityBundle.KernelCoeffComplex`) are the
Schwartz kernels of the complex-linear operators from the tests of `W` to the distributional
sections of `V`. They act on the tests of the dual densities of this bundle. This file constructs
the products

`φ ⊗ t : (x, y) ↦ (v ⊗ ℓ ↦ Re (φ_ℂ x v ⊗ ℓ (t y)))`

of a dual-density test `φ` of `V` and a test `t` of `W`
(`TauCeti.BundleTest.dualDensityProdComplex`), where `φ_ℂ x v = φ x v - i φ x (i v)` is the
complex-linear density-valued form with real part `φ x`.

Dual densities take values in the real density line, and a real-linear form on a complex vector
space is the real part of exactly one complex-linear form. So the product of the two complex
densities `φ_ℂ x v` on `M` and `ℓ (t y)` on `N` enters through its real part
(`TauCeti.BundleTest.dualDensityProdComplex_apply_tmul`). The product is complex-bilinear:
multiplying `t` by `c`, precomposing `φ` with `v ↦ c v` and precomposing `φ ⊗ t` with multiplication
by `c` on the coefficient bundle all give the same test.

Tests of the complex coefficient bundle are compared with those of the real one,
`V ⊠ Hom_ℝ(W, |Λ|_N)`, by precomposing with the quotient map between the two bundles and with its
smooth right inverse. Continuous linear maps on tests of the complex coefficient bundle are
determined by their values on the products `φ ⊗ t`
(`TauCeti.BundleTest.ext_dualDensityProdComplex`), as in the real case
(`TauCeti.BundleTest.ext_dualDensityProd`).

## Main declarations

* `TauCeti.BundleTest.toKernelCoeffComplexCLM` and `TauCeti.BundleTest.ofKernelCoeffComplexCLM`: the
  comparison maps between tests over the real and over the complex coefficient bundle.
* `TauCeti.BundleTest.dualDensityProdComplex`: the product `φ ⊗ t`, with the bilinear form
  `TauCeti.BundleTest.dualDensityProdComplexₗ`; it is continuous in each factor
  (`TauCeti.BundleTest.dualDensityProdComplexRightCLM`,
  `TauCeti.BundleTest.dualDensityProdComplexLeftCLM`). Multiplying it by `(x, y) ↦ f x * g y`
  multiplies `φ` by `f` and `t` by `g`
  (`TauCeti.BundleTest.smulLeftCLM_mulProd_dualDensityProdComplex`).
* `TauCeti.BundleTest.dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM` and
  `TauCeti.BundleTest.precompCLM_fiberSMulCLM_dualDensityProdComplex`: complex bilinearity.
* `TauCeti.BundleTest.ext_dualDensityProdComplex`: continuous linear maps on tests are determined by
  their values on products.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed.,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (distributions on manifolds
  and sections of vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

namespace TauCeti

open DensityBundle ContinuousLinearMap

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
  [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "KerB" => KernelCoeff J V W
local notation "KerC" => KernelCoeffComplex J V W
local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "PKC" => ProjectiveTensor ℂ F (ComplexDualModel G)

namespace BundleTest

/-! ### Tests over the real and the complex coefficient bundle -/

variable (I J F V G W) in
/-- A dual-density test `τ` of the real coefficient bundle `V ⊠ Hom_ℝ(W, |Λ|_N)` gives the test
`p ↦ τ p ∘ σ p` of the complex one, for the right inverse `σ`
(`TauCeti.DensityBundle.kernelCoeffOfComplexCLM`) of the quotient map between them. -/
def toKernelCoeffComplexCLM :
    DualDensityTest (I.prod J) (M × N) PK KerB →L[ℝ] DualDensityTest (I.prod J) (M × N) PKC KerC :=
  precompCLM ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffOfComplexCLM)

@[simp]
theorem toKernelCoeffComplexCLM_apply (τ : DualDensityTest (I.prod J) (M × N) PK KerB)
    (p : M × N) :
    toKernelCoeffComplexCLM I J F V G W τ p = (τ p).comp (kernelCoeffOfComplexCLM J V W p) :=
  precompCLM_apply _ τ p

variable (I J F V G W) in
/-- A dual-density test `τ` of the complex coefficient bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` gives the
test `p ↦ τ p ∘ q p` of the real one, for the quotient map `q`
(`TauCeti.DensityBundle.kernelCoeffToComplexCLM`) between them. -/
def ofKernelCoeffComplexCLM :
    DualDensityTest (I.prod J) (M × N) PKC KerC →L[ℝ] DualDensityTest (I.prod J) (M × N) PK KerB :=
  precompCLM ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffToComplexCLM)

@[simp]
theorem ofKernelCoeffComplexCLM_apply (τ : DualDensityTest (I.prod J) (M × N) PKC KerC)
    (p : M × N) :
    ofKernelCoeffComplexCLM I J F V G W τ p = (τ p).comp (kernelCoeffToComplexCLM J V W p) :=
  precompCLM_apply _ τ p

/-- The comparison map `TauCeti.BundleTest.toKernelCoeffComplexCLM` is a precomposition of
dual-density tests. -/
theorem toKernelCoeffComplexCLM_eq_precompCLM :
    toKernelCoeffComplexCLM I J F V G W =
      precompCLM ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffOfComplexCLM) :=
  (rfl)

/-- The comparison map `TauCeti.BundleTest.ofKernelCoeffComplexCLM` is a precomposition of
dual-density tests. -/
theorem ofKernelCoeffComplexCLM_eq_precompCLM :
    ofKernelCoeffComplexCLM I J F V G W =
      (precompCLM ((contMDiff_hom_bundle_iff _).2 contMDiff_kernelCoeffToComplexCLM) :
        DualDensityTest (I.prod J) (M × N) PKC KerC →L[ℝ]
          DualDensityTest (I.prod J) (M × N) PK KerB) :=
  (rfl)

/-- Every dual-density test of the complex coefficient bundle comes from one of the real one. -/
@[simp]
theorem toKernelCoeffComplexCLM_ofKernelCoeffComplexCLM
    (τ : DualDensityTest (I.prod J) (M × N) PKC KerC) :
    toKernelCoeffComplexCLM I J F V G W (ofKernelCoeffComplexCLM I J F V G W τ) = τ :=
  BundleTest.ext fun p ↦ ContinuousLinearMap.ext fun z ↦ by
    rw [toKernelCoeffComplexCLM_apply, ofKernelCoeffComplexCLM_apply, comp_apply, comp_apply,
      kernelCoeffToComplexCLM_kernelCoeffOfComplexCLM]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ y, Module ℝ (W y)] [∀ y, IsScalarTower ℝ ℂ (W y)]
  [∀ y, ContinuousSMul ℂ (W y)] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W J] in
/-- Two dual-density tests of the complex coefficient bundle agree once their values agree on pure
tensors. -/
theorem ext_kernelCoeffComplex_tmul {τ τ' : DualDensityTest (I.prod J) (M × N) PKC KerC}
    (h : ∀ (p : M × N) (v : V p.1) (ℓ : ComplexDual J W p.2),
      τ p (v ⊗ₜ[ℂ] ℓ : KerC p) = τ' p (v ⊗ₜ[ℂ] ℓ : KerC p)) : τ = τ' :=
  BundleTest.ext fun p ↦ ContinuousLinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v ℓ => exact h p v ℓ
    | add z z' hz hz' =>
      exact (map_add (τ p) z z').trans <|
        (congrArg₂ (· + ·) hz hz').trans (map_add (τ' p) z z').symm

/-! ### Products of tests -/

variable [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]

/-- The **product** `φ ⊗ t` of a dual-density test `φ` of the complex bundle `V` and a test `t` of
the complex bundle `W`, as a test of the `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`-dual densities over `M × N`: the
real part

`(x, y) ↦ (v ⊗ ℓ ↦ Re (φ_ℂ x v ⊗ ℓ (t y)))`

of the product of the complex densities `φ_ℂ x v = φ x v - i φ x (i v)` on `M` and `ℓ (t y)` on `N`
(`TauCeti.BundleTest.dualDensityProdComplex_apply_tmul`). -/
def dualDensityProdComplex (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    DualDensityTest (I.prod J) (M × N) PKC KerC :=
  (2 : ℝ) • toKernelCoeffComplexCLM I J F V G W (φ.dualDensityProd t)

/-- The product `φ ⊗ t` is twice the image of the real product of `φ` and `t` under
`TauCeti.BundleTest.toKernelCoeffComplexCLM`. -/
theorem dualDensityProdComplex_eq_smul (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    φ.dualDensityProdComplex t =
      (2 : ℝ) • toKernelCoeffComplexCLM I J F V G W (φ.dualDensityProd t) :=
  (rfl)

/-- Multiplying the product `φ ⊗ t` by `(x, y) ↦ f x * g y` gives `(f φ) ⊗ (g t)`. -/
theorem smulLeftCLM_mulProd_dualDensityProdComplex
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    smulLeftCLM (f.mulProd g) (φ.dualDensityProdComplex t) =
      (smulLeftCLM f φ).dualDensityProdComplex (smulLeftCLM g t) := by
  rw [dualDensityProdComplex_eq_smul, dualDensityProdComplex_eq_smul,
    ← smulLeftCLM_mulProd_dualDensityProd, map_smul]
  congr 1
  refine BundleTest.ext fun p ↦ ?_
  rw [smulLeftCLM_apply, toKernelCoeffComplexCLM_apply, toKernelCoeffComplexCLM_apply,
    smulLeftCLM_apply, ContinuousLinearMap.smul_comp]

/-- The product `φ ⊗ t` sends `v ⊗ ℓ` at `p` to `φ v ⊗ Re (ℓ t) + φ (i v) ⊗ Im (ℓ t)`, the real part
of the product of the complex densities `φ v - i φ (i v)` and `ℓ t`. -/
@[simp]
theorem dualDensityProdComplex_apply_tmul (φ : DualDensityTest I M F V) (t : BundleTest J G W)
    (p : M × N) (v : V p.1) (ℓ : ComplexDual J W p.2) :
    φ.dualDensityProdComplex t p (v ⊗ₜ[ℂ] ℓ : KerC p) =
      externalTensorEquiv p (φ p.1 v ⊗ₜ[ℝ] realPart (DensityBundle J N p.2) (ℓ (t p.2))) +
        externalTensorEquiv p
          (φ p.1 (Complex.I • v) ⊗ₜ[ℝ] imaginaryPart (DensityBundle J N p.2) (ℓ (t p.2))) := by
  have h : ComplexDual.realPartEquiv J W p.2 (Complex.I • ℓ) (t p.2) =
      -imaginaryPart (DensityBundle J N p.2) (ℓ (t p.2)) := by
    rw [ComplexDual.realPartEquiv_smul_apply, ComplexDual.realPartEquiv_apply_apply, map_smul]
    simp
  simp [dualDensityProdComplex_eq_smul, kernelCoeffOfComplexCLM_tmul, dualDensityProd_apply_tmul, h]

/-- Composing the product `φ ⊗ t` with the quotient map from the real to the complex coefficient
bundle gives `φ ⊗ t - (φ ∘ i) ⊗ (i t)`, a combination of real products of tests. -/
theorem ofKernelCoeffComplexCLM_dualDensityProdComplex (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    ofKernelCoeffComplexCLM I J F V G W (φ.dualDensityProdComplex t) =
      φ.dualDensityProd t - (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) φ).dualDensityProd
        (Complex.I • t) :=
  BundleTest.ext fun p ↦ ContinuousLinearMap.coe_injective <|
    ExternalTensor.linearMap_ext fun v r ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ofKernelCoeffComplexCLM_apply,
        BundleTest.sub_apply]
      simp [dualDensityProd_apply_tmul, ComplexDual.realPartEquiv_symm_apply_apply,
        sub_eq_add_neg]

/-- **The product is complex-bilinear**, first form: multiplying the test `t` by a complex number
`c` is precomposing the dual-density test `φ` with `v ↦ c v`. -/
@[simp]
theorem dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM (c : ℂ)
    (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    φ.dualDensityProdComplex (c • t) =
      (precompCLM (contMDiff_fiberSMulCLM F V c) φ).dualDensityProdComplex t := by
  refine ext_kernelCoeffComplex_tmul fun p v ℓ ↦ ?_
  have h (z : V p.1) : φ p.1 (c • z) = c.re • φ p.1 z + c.im • φ p.1 (Complex.I • z) := by
    rw [← Complex.re_smul_add_im_smul c z, map_add, map_smul, map_smul]
  simp only [dualDensityProdComplex_apply_tmul, externalTensorEquiv_tmul, precompCLM_apply,
    comp_apply, fiberSMulCLM_apply, smul_apply_of_normedAlgebra, map_smul, realPart_smul,
    imaginaryPart_smul]
  rw [h v, h (Complex.I • v), Complex.I_smul_I_smul, map_neg]
  simp only [add_prod, prod_add, smul_prod, prod_smul, sub_eq_add_neg, neg_prod, prod_neg]
  module

/-- **The product is complex-bilinear**, second form: precomposing the product `φ ⊗ t` with
multiplication by a complex number `c` on the coefficient bundle is precomposing `φ` with
`v ↦ c v`. -/
@[simp]
theorem precompCLM_fiberSMulCLM_dualDensityProdComplex (c : ℂ) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    precompCLM (contMDiff_fiberSMulCLM PKC KerC c) (φ.dualDensityProdComplex t) =
      (precompCLM (contMDiff_fiberSMulCLM F V c) φ).dualDensityProdComplex t := by
  refine ext_kernelCoeffComplex_tmul fun p v ℓ ↦ ?_
  rw [precompCLM_apply, comp_apply, fiberSMulCLM_apply, ExternalTensor.smul_tmul',
    dualDensityProdComplex_apply_tmul, dualDensityProdComplex_apply_tmul]
  simp [smul_comm c Complex.I v]

variable (I J F V G W) in
/-- The product `φ ⊗ t` of tests of complex bundles, as a real-bilinear map. -/
def dualDensityProdComplexₗ :
    DualDensityTest I M F V →ₗ[ℝ] BundleTest J G W →ₗ[ℝ]
      DualDensityTest (I.prod J) (M × N) PKC KerC :=
  (2 : ℝ) • (dualDensityProdₗ I J F V G W).compr₂ (toKernelCoeffComplexCLM I J F V G W).toLinearMap

@[simp]
theorem dualDensityProdComplexₗ_apply (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    dualDensityProdComplexₗ I J F V G W φ t = φ.dualDensityProdComplex t := by
  simp [dualDensityProdComplexₗ, dualDensityProdComplex]

/-- The product with the zero dual-density test on the left vanishes. -/
@[simp]
theorem zero_dualDensityProdComplex (t : BundleTest J G W) :
    (0 : DualDensityTest I M F V).dualDensityProdComplex t = 0 := by
  rw [← dualDensityProdComplexₗ_apply, LinearMap.map_zero₂]

/-- The product with the zero test on the right vanishes. -/
@[simp]
theorem dualDensityProdComplex_zero (φ : DualDensityTest I M F V) :
    φ.dualDensityProdComplex (0 : BundleTest J G W) = 0 := by
  rw [← dualDensityProdComplexₗ_apply, map_zero]

/-- The product `φ ⊗ t` is additive in `φ`. -/
theorem add_dualDensityProdComplex (φ φ' : DualDensityTest I M F V) (t : BundleTest J G W) :
    (φ + φ').dualDensityProdComplex t =
      φ.dualDensityProdComplex t + φ'.dualDensityProdComplex t := by
  simp only [← dualDensityProdComplexₗ_apply, LinearMap.map_add₂]

/-- The product `φ ⊗ t` is additive in `t`. -/
theorem dualDensityProdComplex_add (φ : DualDensityTest I M F V) (t t' : BundleTest J G W) :
    φ.dualDensityProdComplex (t + t') =
      φ.dualDensityProdComplex t + φ.dualDensityProdComplex t' := by
  simp only [← dualDensityProdComplexₗ_apply, map_add]

/-- The product `φ ⊗ t` is real-homogeneous in `φ`. -/
theorem smul_dualDensityProdComplex (a : ℝ) (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    (a • φ).dualDensityProdComplex t = a • φ.dualDensityProdComplex t := by
  simp only [← dualDensityProdComplexₗ_apply, LinearMap.map_smul₂]

/-- The product `φ ⊗ t` is real-homogeneous in `t`. For complex scalars see
`TauCeti.BundleTest.dualDensityProdComplex_smul_eq_precompCLM_fiberSMulCLM`. -/
theorem dualDensityProdComplex_smul (a : ℝ) (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    φ.dualDensityProdComplex (a • t) = a • φ.dualDensityProdComplex t := by
  simp only [← dualDensityProdComplexₗ_apply, map_smul]

/-- The product `φ ⊗ t` of a dual-density test `φ` of `V` and a fixed test `t` of `W`
(`TauCeti.BundleTest.dualDensityProdComplex`), as a continuous linear map in `φ`. -/
def dualDensityProdComplexRightCLM (t : BundleTest J G W) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest (I.prod J) (M × N) PKC KerC :=
  (2 : ℝ) • toKernelCoeffComplexCLM I J F V G W ∘L dualDensityProdRightCLM t

@[simp]
theorem dualDensityProdComplexRightCLM_apply (t : BundleTest J G W) (φ : DualDensityTest I M F V) :
    dualDensityProdComplexRightCLM t φ = φ.dualDensityProdComplex t := by
  simp [dualDensityProdComplexRightCLM, dualDensityProdComplex_eq_smul]

/-- The product `φ ⊗ t` of a fixed dual-density test `φ` of `V` and a test `t` of `W`
(`TauCeti.BundleTest.dualDensityProdComplex`), as a continuous linear map in `t`. -/
def dualDensityProdComplexLeftCLM (φ : DualDensityTest I M F V) :
    BundleTest J G W →L[ℝ] DualDensityTest (I.prod J) (M × N) PKC KerC :=
  (2 : ℝ) • toKernelCoeffComplexCLM I J F V G W ∘L dualDensityProdLeftCLM φ

@[simp]
theorem dualDensityProdComplexLeftCLM_apply (φ : DualDensityTest I M F V) (t : BundleTest J G W) :
    dualDensityProdComplexLeftCLM φ t = φ.dualDensityProdComplex t := by
  simp [dualDensityProdComplexLeftCLM, dualDensityProdComplex_eq_smul]

/-- The product `φ ⊗ t` is supported in the product of the supports of `φ` and `t`. -/
theorem tsupport_dualDensityProdComplex_subset (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    closure {p | φ.dualDensityProdComplex t p ≠ 0} ⊆
      closure {x | φ x ≠ 0} ×ˢ closure {y | t y ≠ 0} := by
  have h : {p | φ.dualDensityProdComplex t p ≠ 0} ⊆ {p | φ.dualDensityProd t p ≠ 0} :=
    fun p hp h ↦ hp <| by
      rw [dualDensityProdComplex, BundleTest.smul_apply, toKernelCoeffComplexCLM_apply, h,
        zero_comp, smul_zero]
  exact (closure_mono h).trans (tsupport_dualDensityProd_subset φ t)

/-- **Distributional sections of `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` are determined by their values on
products.** Two continuous real-linear maps on the tests of the dual densities of this bundle agree
once they agree on every product `φ ⊗ t`. -/
theorem ext_dualDensityProdComplex [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [J.Boundaryless] [SigmaCompactSpace N] [T2Space N] {A : Type*} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] [T2Space A] {K K' : DualDensityTest (I.prod J) (M × N) PKC KerC →L[ℝ] A}
    (h : ∀ (φ : DualDensityTest I M F V) (t : BundleTest J G W),
      K (φ.dualDensityProdComplex t) = K' (φ.dualDensityProdComplex t)) : K = K' := by
  have H : K ∘L toKernelCoeffComplexCLM I J F V G W = K' ∘L toKernelCoeffComplexCLM I J F V G W :=
    ext_dualDensityProd fun φ t ↦ by
      have := h φ t
      rw [dualDensityProdComplex, map_smul, map_smul] at this
      exact smul_right_injective A (two_ne_zero (α := ℝ)) this
  refine ContinuousLinearMap.ext fun τ ↦ ?_
  rw [← toKernelCoeffComplexCLM_ofKernelCoeffComplexCLM τ]
  exact DFunLike.congr_fun H (ofKernelCoeffComplexCLM I J F V G W τ)

end BundleTest

end TauCeti
