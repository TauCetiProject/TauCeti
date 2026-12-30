/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.RealToComplex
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

* `TauCeti.BundleTest.externalTensorToComplexCLM`, `TauCeti.BundleTest.externalTensorOfComplexCLM`:
  the quotient map from the bundle tests of the real external tensor product to those of the complex
  one, and its right inverse.
* `TauCeti.BundleTest.externalTensorComplex`: the complex external tensor product of bundle tests,
  with its complex-bilinear form `TauCeti.BundleTest.externalTensorComplexₗ` and the continuous
  linear maps `TauCeti.BundleTest.externalTensorComplexRightCLM` and
  `TauCeti.BundleTest.externalTensorComplexLeftCLM` with one factor fixed.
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

namespace TauCeti

namespace BundleTest

/-! ### From real to complex external tensor products -/

/-- The quotient map from the bundle tests of the real external tensor product of two complex
vector bundles to those of the complex one, `Φ ↦ (p ↦ q (Φ p))` for the fibrewise quotient map
`q (v ⊗ w) = v ⊗ w` (`TauCeti.externalTensorToComplexCLM`). -/
def externalTensorToComplexCLM :
    BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  mapCLM (fun p ↦ (TauCeti.externalTensorToComplexCLM V W p).toLinearMap)
    (((contMDiff_externalTensorToComplexCLM (I := I.prod J) (V := V) (W := W) (F := F)
      (F' := F')).comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id)

/-- The quotient map acts on bundle tests fibrewise. -/
@[simp]
theorem externalTensorToComplexCLM_apply
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) (p : M × N) :
    externalTensorToComplexCLM Φ p = TauCeti.externalTensorToComplexCLM V W p (Φ p) :=
  mapCLM_apply ..

/-- The map from the bundle tests of the complex external tensor product of two complex vector
bundles to those of the real one, `Φ ↦ (p ↦ σ (Φ p))` for the fibrewise map
`σ (v ⊗ w) = (v ⊗ w - (i v) ⊗ (i w)) / 2` (`TauCeti.externalTensorOfComplex`). It is a right inverse
of the quotient map (`TauCeti.BundleTest.externalTensorToComplexCLM_externalTensorOfComplexCLM`). -/
def externalTensorOfComplexCLM :
    BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) →L[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) :=
  mapCLM (externalTensorOfComplex V W) contMDiff_externalTensorOfComplex

/-- The right inverse of the quotient map acts on bundle tests fibrewise. -/
@[simp]
theorem externalTensorOfComplexCLM_apply
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)) (p : M × N) :
    externalTensorOfComplexCLM Φ p = externalTensorOfComplex V W p (Φ p) :=
  mapCLM_apply ..

/-- Every bundle test of the complex external tensor product is the image of its lift to the real
one. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensorOfComplexCLM
    (Φ : BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W)) :
    externalTensorToComplexCLM (externalTensorOfComplexCLM Φ) = Φ :=
  BundleTest.ext fun p ↦ by simp

/-- The quotient map from the bundle tests of the real external tensor product to those of the
complex one is surjective. -/
theorem externalTensorToComplexCLM_surjective :
    Function.Surjective (externalTensorToComplexCLM :
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) → _) :=
  Function.RightInverse.surjective externalTensorToComplexCLM_externalTensorOfComplexCLM

end BundleTest

end TauCeti

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]

namespace TauCeti

namespace BundleTest

/-! ### Complex external tensor products of bundle tests -/

/-- The **complex external tensor product** `(s ⊠ t)(x, y) = s x ⊗ t y` of a bundle test `s` of the
complex vector bundle `V` over `M` and a bundle test `t` of the complex vector bundle `W` over `N`,
a bundle test of `V ⊠ W` over `M × N`. -/
def externalTensorComplex (s : BundleTest I F V) (t : BundleTest J F' W) :
    BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  externalTensorToComplexCLM (s.externalTensor t)

/-- The complex external tensor product of bundle tests is `(s ⊠ t)(x, y) = s x ⊗ t y`. -/
@[simp]
theorem externalTensorComplex_apply (s : BundleTest I F V) (t : BundleTest J F' W) (p : M × N) :
    s.externalTensorComplex t p = (s p.1 ⊗ₜ[ℂ] t p.2 : ExternalTensor ℂ V W p) := by
  rw [externalTensorComplex, externalTensorToComplexCLM_apply, externalTensor_apply,
    externalTensorToComplexCLM_tmul]

/-- The quotient map sends the real external tensor product of two bundle tests to the complex
one. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensor (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorToComplexCLM (s.externalTensor t) = s.externalTensorComplex t :=
  (rfl)

/-- The lift of `s ⊠ t` to the real external tensor product is `(s ⊠ t - (i s) ⊠ (i t)) / 2`. -/
theorem externalTensorOfComplexCLM_externalTensorComplex (s : BundleTest I F V)
    (t : BundleTest J F' W) :
    externalTensorOfComplexCLM (s.externalTensorComplex t) =
      (2⁻¹ : ℝ) • (s.externalTensor t - (Complex.I • s).externalTensor (Complex.I • t)) :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorOfComplexCLM_apply, externalTensorComplex_apply,
      externalTensorOfComplex_tmul, smul_apply, sub_apply, externalTensor_apply,
      smul_apply_of_normedAlgebra]

/-- The closed support of `s ⊠ t` lies in the product of the closed supports of `s` and `t`. -/
theorem tsupport_externalTensorComplex_subset (s : BundleTest I F V) (t : BundleTest J F' W) :
    closure {p | s.externalTensorComplex t p ≠ 0} ⊆
      closure {x | s x ≠ 0} ×ˢ closure {y | t y ≠ 0} :=
  (closure_mono fun p ↦ mt fun h ↦ by
    rw [externalTensorComplex, externalTensorToComplexCLM_apply, h, map_zero]).trans
    (tsupport_externalTensor_subset s t)

/-- The complex external tensor product with the zero test on the left vanishes. -/
@[simp]
theorem zero_externalTensorComplex (t : BundleTest J F' W) :
    (0 : BundleTest I F V).externalTensorComplex t = 0 := by
  rw [externalTensorComplex, zero_externalTensor, map_zero]

/-- The complex external tensor product with the zero test on the right vanishes. -/
@[simp]
theorem externalTensorComplex_zero (s : BundleTest I F V) :
    s.externalTensorComplex (0 : BundleTest J F' W) = 0 := by
  rw [externalTensorComplex, externalTensor_zero, map_zero]

/-- The complex external tensor product of bundle tests is additive in its first factor. -/
theorem add_externalTensorComplex (s s' : BundleTest I F V) (t : BundleTest J F' W) :
    (s + s').externalTensorComplex t = s.externalTensorComplex t + s'.externalTensorComplex t := by
  simp only [externalTensorComplex, add_externalTensor, map_add]

/-- The complex external tensor product of bundle tests is additive in its second factor. -/
theorem externalTensorComplex_add (s : BundleTest I F V) (t t' : BundleTest J F' W) :
    s.externalTensorComplex (t + t') = s.externalTensorComplex t + s.externalTensorComplex t' := by
  simp only [externalTensorComplex, externalTensor_add, map_add]

/-- The complex external tensor product of bundle tests is complex-homogeneous in its first
factor. -/
theorem smul_externalTensorComplex (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W) :
    (c • s).externalTensorComplex t = c • s.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, smul_apply_of_normedAlgebra, ExternalTensor.smul_tmul']

/-- The complex external tensor product of bundle tests is complex-homogeneous in its second
factor. -/
theorem externalTensorComplex_smul (c : ℂ) (s : BundleTest I F V) (t : BundleTest J F' W) :
    s.externalTensorComplex (c • t) = c • s.externalTensorComplex t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensorComplex_apply, smul_apply_of_normedAlgebra, ExternalTensor.tmul_smul]

/-- The complex external tensor product of bundle tests, as a complex-bilinear map. -/
def externalTensorComplexₗ :
    BundleTest I F V →ₗ[ℂ] BundleTest J F' W →ₗ[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) :=
  LinearMap.mk₂ ℂ externalTensorComplex add_externalTensorComplex smul_externalTensorComplex
    externalTensorComplex_add externalTensorComplex_smul

/-- The bilinear map `externalTensorComplexₗ` sends `s` and `t` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexₗ_apply (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorComplexₗ s t = s.externalTensorComplex t :=
  (rfl)

/-- The complex external tensor product `s ↦ s ⊠ t` with a fixed bundle test `t` of `W`, a
continuous complex-linear map from the bundle tests of `V` to those of `V ⊠ W`. -/
def externalTensorComplexRightCLM (t : BundleTest J F' W) :
    BundleTest I F V →L[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) where
  toLinearMap := externalTensorComplexₗ.flip t
  cont := (externalTensorToComplexCLM (I := I) (J := J) (F := F) (F' := F') (V := V)
    (W := W)).continuous.comp
    ((externalTensorRightCLM (I := I) (F := F) (V := V) t).continuous.congr
      (externalTensorRightCLM_apply t))

/-- The map `externalTensorComplexRightCLM t` sends `s` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexRightCLM_apply (t : BundleTest J F' W) (s : BundleTest I F V) :
    externalTensorComplexRightCLM t s = s.externalTensorComplex t :=
  (rfl)

/-- The complex external tensor product `t ↦ s ⊠ t` with a fixed bundle test `s` of `V`, a
continuous complex-linear map from the bundle tests of `W` to those of `V ⊠ W`. -/
def externalTensorComplexLeftCLM (s : BundleTest I F V) :
    BundleTest J F' W →L[ℂ]
      BundleTest (I.prod J) (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) where
  toLinearMap := externalTensorComplexₗ s
  cont := (externalTensorToComplexCLM (I := I) (J := J) (F := F) (F' := F') (V := V)
    (W := W)).continuous.comp
    ((externalTensorLeftCLM (J := J) (G := F') (W := W) s).continuous.congr
      (externalTensorLeftCLM_apply s))

/-- The map `externalTensorComplexLeftCLM s` sends `t` to `s ⊠ t`. -/
@[simp]
theorem externalTensorComplexLeftCLM_apply (s : BundleTest I F V) (t : BundleTest J F' W) :
    externalTensorComplexLeftCLM s t = s.externalTensorComplex t :=
  (rfl)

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
  have hsmul (c : ℂ) Φ : K₀ (c • Φ) = c • K₀ Φ :=
    DFunLike.congr_fun (ext_externalTensorComplex_real
      (K₁ := K₀ ∘L ⟨DistribSMul.toLinearMap ℝ _ c, continuous_const_smul c⟩)
      (K₂ := (⟨DistribSMul.toLinearMap ℝ _ c, continuous_const_smul c⟩ : G →L[ℝ] G) ∘L K₀)
      fun s t ↦ by
        change K₀ (c • s.externalTensorComplex t) = c • K₀ (s.externalTensorComplex t)
        rw [← smul_externalTensorComplex, hK₀, hK₀, h₁]) Φ
  refine ⟨⟨{ toFun := K₀, map_add' := map_add K₀, map_smul' := hsmul }, K₀.continuous⟩,
    ext_externalTensor hK₀, fun K hK ↦ ext_externalTensorComplex fun s t ↦ ?_⟩
  exact (DFunLike.congr_fun hK (s.externalTensor t)).trans (hK₀ s t).symm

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
  have hKB s t : K (s.externalTensorComplex t) = B s t :=
    (DFunLike.congr_fun hK (s.externalTensor t)).trans (hK' s t)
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
