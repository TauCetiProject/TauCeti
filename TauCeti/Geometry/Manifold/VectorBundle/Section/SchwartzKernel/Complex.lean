/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
import TauCeti.Topology.Algebra.Module.Spaces.UniformConvergenceCLM

/-!
# The Schwartz kernel theorem for complex vector bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional real
models, and let `V → M` and `W → N` be finite-rank smooth complex vector bundles. Their complex
external tensor product `V ⊠ W` is the complex vector bundle over `M × N` with fibre
`V x ⊗[ℂ] W y` over `(x, y)`. The external tensor product of a bundle test `s` of `V` and a bundle
test `t` of `W` is the bundle test

`(s ⊠ t)(x, y) = s x ⊗ t y`

of `V ⊠ W` (`TauCeti.BundleTest.externalTensorComplex`), complex-bilinear and continuous in each
factor. The **Schwartz kernel theorem** says that every complex-bilinear map `B` on the bundle tests
of `V` and of `W`, with values in a complex Banach space `G`, which is continuous in each variable
is given by a unique *kernel*: a continuous complex-linear map `K` on the bundle tests of `V ⊠ W`
with

`K (s ⊠ t) = B s t`

for all `s` and `t` (`LinearMap.existsUnique_schwartzKernel_externalTensorComplex_of_continuous`).
In operator form, the continuous complex-linear maps `A` from the bundle tests of `W` to the
`G`-valued continuous complex-linear functionals on the bundle tests of `V` are exactly the
operators `t ↦ (s ↦ K (s ⊠ t))` of the kernels `K`, each of a unique one
(`ContinuousLinearMap.existsUnique_externalTensorComplexKernelOperator_eq`).

## Proof

As real bundles, `V` and `W` have a real external tensor product, with fibres `V x ⊗[ℝ] W y`, for
which the kernel theorem is known
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`). The quotient maps
`V x ⊗[ℝ] W y → V x ⊗[ℂ] W y` form a smooth bundle map `q`, which acts on bundle tests
(`TauCeti.BundleTest.externalTensorToComplexCLM`) and sends the real external tensor product of `s`
and `t` to the complex one. It has the smooth right inverse

`σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2`

(`TauCeti.BundleTest.externalTensorOfComplexCLM`), so `q` is surjective on bundle tests, and kernels
on `V ⊠ W` are determined by their values on external tensor products
(`TauCeti.BundleTest.ext_externalTensorComplex`).

For existence, let `K'` be a real-linear kernel on the real external tensor product which is
complex-homogeneous in each factor, `K' (c s ⊠ t) = c K' (s ⊠ t) = K' (s ⊠ c t)`. Then `K = K' ∘ σ`
satisfies `K ∘ q = K'`, since `i² = -1` gives this on external tensor products, and `K` is
complex-linear, again by comparison on external tensor products. So `K'` descends to a unique
complex-linear kernel on `V ⊠ W`
(`ContinuousLinearMap.existsUnique_comp_externalTensorToComplexCLM_eq`). The kernel of a
complex-bilinear map `B` is the descent of its real kernel.

## Main declarations

* `TauCeti.BundleTest.ext_externalTensorComplex`: kernels are determined by their values on external
  tensor products.
* `ContinuousLinearMap.existsUnique_comp_externalTensorToComplexCLM_eq`: the complex-homogeneous
  real kernels are the complex kernels composed with the quotient map.
* `LinearMap.existsUnique_schwartzKernel_externalTensorComplex_of_continuous`,
  `ContinuousLinearMap.existsUnique_schwartzKernel_externalTensorComplex`: **the Schwartz kernel
  theorem for complex vector bundles**.
* `ContinuousLinearMap.externalTensorComplexKernelOperator`: the operator with a given kernel, and
  `ContinuousLinearMap.existsUnique_externalTensorComplexKernelOperator_eq`, the correspondence
  between kernels and operators.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (distributions on manifolds
  and sections of vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [VectorBundle ℂ F' W] [ContMDiffVectorBundle ∞ F' W J]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]

namespace TauCeti

namespace BundleTest

/-! ### Kernels are determined by external tensor products -/

section Uniqueness

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [T2Space N]
  [SigmaCompactSpace N] {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]

/-- Two continuous real-linear maps on the bundle tests of the complex external tensor product
`V ⊠ W` agree once they agree on every external tensor product `s ⊠ t`. -/
theorem ext_externalTensorComplex_real [Module ℝ G]
    {K₁ K₂ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℝ] G}
    (h : ∀ s t, K₁ (externalTensorComplex s t) = K₂ (externalTensorComplex s t)) : K₁ = K₂ := by
  have hK : K₁ ∘L externalTensorToComplexCLM = K₂ ∘L externalTensorToComplexCLM :=
    ext_externalTensor fun s t ↦ by simpa using h s t
  ext Φ
  obtain ⟨Φ, rfl⟩ := externalTensorToComplexCLM_surjective Φ
  exact DFunLike.congr_fun hK Φ

/-- **Kernels with coefficients in complex vector bundles are determined by their values on external
tensor products.** Two continuous complex-linear maps on the bundle tests of the complex external
tensor product `V ⊠ W` agree once they agree on every `s ⊠ t`. -/
theorem ext_externalTensorComplex [Module ℂ G]
    {K₁ K₂ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G}
    (h : ∀ s t, K₁ (externalTensorComplex s t) = K₂ (externalTensorComplex s t)) : K₁ = K₂ :=
  ContinuousLinearMap.ext fun Φ ↦ DFunLike.congr_fun (ext_externalTensorComplex_real
    (K₁ := K₁.restrictScalars ℝ) (K₂ := K₂.restrictScalars ℝ) h) Φ

end Uniqueness

end BundleTest

end TauCeti

open TauCeti TauCeti.BundleTest

/-! ### Descent of kernels from the real to the complex external tensor product -/

section Kernel

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [T2Space N]
  [SigmaCompactSpace N]

/-- **Complex-homogeneous real kernels descend to complex kernels.** Let `K'` be a continuous
real-linear map on the bundle tests of the real external tensor product of two complex vector
bundles, with values in a complex topological vector space, which is complex-homogeneous in each
factor of an external tensor product `s ⊠ t`. Then `K'` factors through the quotient map
(`TauCeti.BundleTest.externalTensorToComplexCLM`) as a unique continuous complex-linear map `K` on
the bundle tests of the complex external tensor product. -/
theorem ContinuousLinearMap.existsUnique_comp_externalTensorToComplexCLM_eq
    {G : Type*} [AddCommGroup G] [Module ℝ G] [Module ℂ G] [IsScalarTower ℝ ℂ G]
    [TopologicalSpace G] [T2Space G] [ContinuousConstSMul ℂ G]
    (K' : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G)
    (h₁ : ∀ (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W),
      K' ((c • s).externalTensor t) = c • K' (s.externalTensor t))
    (h₂ : ∀ (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W),
      K' (s.externalTensor (c • t)) = c • K' (s.externalTensor t)) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G,
      K.restrictScalars ℝ ∘L externalTensorToComplexCLM = K' := by
  let K₀ := K' ∘L externalTensorOfComplexCLM
  have hK₀ (s : BundleTest I F V) (t : BundleTest J F' W) :
      K₀ (s.externalTensorComplex t) = K' (s.externalTensor t) := by
    simp only [K₀, ContinuousLinearMap.comp_apply,
      externalTensorOfComplexCLM_externalTensorComplex, map_smul, map_sub, h₁, h₂, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    module
  have hsmul (c : ℂ) Φ : K₀ (c • Φ) = c • K₀ Φ := by
    have h : K₀ ∘L (c • ContinuousLinearMap.id ℝ
        (BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W))) = c • K₀ :=
      ext_externalTensorComplex_real fun s t ↦ by
        simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
          ContinuousLinearMap.id_apply]
        rw [← smul_externalTensorComplex, hK₀, hK₀, h₁]
    simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun h Φ
  refine ⟨⟨{ toFun := K₀, map_add' := map_add K₀, map_smul' := hsmul }, K₀.continuous⟩,
    ext_externalTensor fun s t ↦ ?_, fun K hK ↦ ext_externalTensorComplex fun s t ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      externalTensorToComplexCLM_externalTensor, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk] using hK₀ s t
  · have h := DFunLike.congr_fun hK (s.externalTensor t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      externalTensorToComplexCLM_externalTensor] at h
    simpa only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] using
      h.trans (hK₀ s t).symm

/-! ### The kernel theorem -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **The Schwartz kernel theorem for complex vector bundles.** Let `V → M` and `W → N` be
finite-rank smooth complex vector bundles, and let `B` be a complex-bilinear map on the bundle tests
of `V` and of `W`, with values in a complex Banach space `G`, which is continuous in each variable.
Then there is a unique continuous complex-linear map `K` on the bundle tests of the complex external
tensor product `V ⊠ W` over `M × N`, the kernel of `B`, with `K (s ⊠ t) = B s t` for all bundle
tests `s` of `V` and `t` of `W`. -/
theorem LinearMap.existsUnique_schwartzKernel_externalTensorComplex_of_continuous
    (B : BundleTest I F V →ₗ[ℂ] BundleTest J F' W →ₗ[ℂ] G)
    (h₁ : ∀ t, Continuous fun s ↦ B s t) (h₂ : ∀ s, Continuous (B s)) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G,
      ∀ s t, K (s.externalTensorComplex t) = B s t := by
  obtain ⟨K', hK', -⟩ :=
    (B.restrictScalars₁₂ ℝ ℝ).existsUnique_schwartzKernel_externalTensor_of_continuous h₁ h₂
  simp only [LinearMap.restrictScalars₁₂_apply_apply] at hK'
  obtain ⟨K, hK, -⟩ := K'.existsUnique_comp_externalTensorToComplexCLM_eq
    (fun c s t ↦ by rw [hK', hK', LinearMap.map_smul₂])
    (fun c s t ↦ by rw [hK', hK', map_smul])
  have hKB s t : K (s.externalTensorComplex t) = B s t := by
    have h := DFunLike.congr_fun hK (s.externalTensor t)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      externalTensorToComplexCLM_externalTensor] at h
    exact h.trans (hK' s t)
  exact ⟨K, hKB, fun K₁ hK₁ ↦ ext_externalTensorComplex fun s t ↦
    (hK₁ s t).trans (hKB s t).symm⟩

/-- **The Schwartz kernel theorem for complex vector bundles, operator form.** Every continuous
complex-linear map `A` from the bundle tests of `W` over `N` to the `G`-valued continuous
complex-linear functionals on the bundle tests of `V` over `M`, with the topology of compact
convergence, has a unique kernel: a continuous complex-linear map `K` on the bundle tests of the
complex external tensor product `V ⊠ W` over `M × N` with `K (s ⊠ t) = A t s`. -/
theorem ContinuousLinearMap.existsUnique_schwartzKernel_externalTensorComplex
    (A : BundleTest J F' W →L[ℂ] (BundleTest I F V →L_c[ℂ] G)) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G,
      ∀ s t, K (s.externalTensorComplex t) = A t s :=
  LinearMap.existsUnique_schwartzKernel_externalTensorComplex_of_continuous
    (LinearMap.mk₂ ℂ (fun s t ↦ A t s) (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun t ↦ map_continuous (A t))
    (fun s ↦ (ContinuousEvalConst.continuous_eval_const s).comp A.continuous)

end Kernel

/-! ### Operators with a given kernel -/

section KernelOperator

variable [T2Space N] [SigmaCompactSpace N] {G' : Type*} [AddCommGroup G'] [Module ℝ G']
  [Module ℂ G'] [IsScalarTower ℝ ℂ G'] [TopologicalSpace G'] [IsTopologicalAddGroup G']
  [ContinuousConstSMul ℂ G'] [PolynormableSpace ℝ G']

/-- **The operator with kernel `K` on complex vector bundles.** A continuous complex-linear map `K`
on the bundle tests of the complex external tensor product `V ⊠ W` over `M × N`, with values in a
locally convex complex space `G'`, defines the continuous complex-linear map `t ↦ (s ↦ K (s ⊠ t))`
from the bundle tests of `W` to the `G'`-valued continuous complex-linear functionals on the bundle
tests of `V`, with the topology of compact convergence. -/
def ContinuousLinearMap.externalTensorComplexKernelOperator
    (K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G') :
    BundleTest J F' W →L[ℂ] (BundleTest I F V →L_c[ℂ] G') where
  toFun t := toUniformConvergenceCLM _ G' _ (K.comp (externalTensorComplexRightCLM t))
  map_add' t t' := by ext s; simp [externalTensorComplex_add]
  map_smul' c t := by ext s; simp [externalTensorComplex_smul]
  cont := (UniformConvergenceCLM.isEmbedding_restrictScalars ℝ _).continuous_iff.2
    ((K.restrictScalars ℝ ∘L
      externalTensorToComplexCLM).externalTensorKernelOperator.continuous.congr
        fun t ↦ by ext s; simp)

/-- The operator with kernel `K` pairs `t` with `s` to `K (s ⊠ t)`. -/
@[simp]
theorem ContinuousLinearMap.externalTensorComplexKernelOperator_apply
    (K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G')
    (t : BundleTest J F' W) (s : BundleTest I F V) :
    K.externalTensorComplexKernelOperator t s = K (s.externalTensorComplex t) := by
  simp [externalTensorComplexKernelOperator]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless]

/-- A kernel on complex vector bundles is determined by its operator. -/
theorem ContinuousLinearMap.externalTensorComplexKernelOperator_injective [T2Space G'] :
    Function.Injective (externalTensorComplexKernelOperator :
      (BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G') → _) :=
  fun K K' h ↦ ext_externalTensorComplex fun s t ↦ by
    simpa using DFunLike.congr_fun (DFunLike.congr_fun h t) s

/-- **The Schwartz kernel theorem for complex vector bundles, as a correspondence.** Every
continuous complex-linear map `A` from the bundle tests of `W` over `N` to the `G`-valued continuous
complex-linear functionals on the bundle tests of `V` over `M`, with the topology of compact
convergence, is the operator of a unique kernel `K` on the bundle tests of the complex external
tensor product `V ⊠ W`. -/
theorem ContinuousLinearMap.existsUnique_externalTensorComplexKernelOperator_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : BundleTest J F' W →L[ℂ] (BundleTest I F V →L_c[ℂ] G)) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℂ] G,
      K.externalTensorComplexKernelOperator = A := by
  obtain ⟨K, hK, -⟩ := A.existsUnique_schwartzKernel_externalTensorComplex
  have hKA : K.externalTensorComplexKernelOperator = A := by
    ext t s
    simp [hK]
  exact ⟨K, hKA, fun K' hK' ↦ externalTensorComplexKernelOperator_injective (hK'.trans hKA.symm)⟩

end KernelOperator
