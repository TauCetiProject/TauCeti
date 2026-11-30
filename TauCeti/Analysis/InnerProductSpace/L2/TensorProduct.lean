/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# `L²` of a product measure is the completed Hilbert tensor product

For σ-finite measures `μ` and `ν`, the space `L²(μ ⊗ ν)` is the completed Hilbert tensor product
of `L²(μ)` and `L²(ν)`: there is a unique unitary

`Completion (L²(μ) ⊗[𝕜] L²(ν)) ≃ₗᵢ[𝕜] L²(μ ⊗ ν)`

sending each elementary tensor `f ⊗ g` to the class of the pointwise product
`(x, y) ↦ f x * g y` (`MeasureTheory.Lp.completedTensorProdEquiv`). Here `L²(μ) ⊗[𝕜] L²(ν)` is the
algebraic tensor product with Mathlib's tensor inner product
`⟪f₁ ⊗ g₁, f₂ ⊗ g₂⟫ = ⟪f₁, f₂⟫ * ⟪g₁, g₂⟫`, and `Completion` is its uniform completion. This is the
form in which operators on the two factors, such as elliptic operators on two compact manifolds,
act on functions on the product: an operator acting on each factor separately is an operator on
the completed tensor product, and this unitary carries it to `L²` of the product.

The construction has two steps.

* By Fubini's theorem the pointwise product preserves the tensor inner product
  (`MeasureTheory.Lp.inner_prodMul`), so the linear map
  `MeasureTheory.Lp.tensorProdMul : L²(μ) ⊗[𝕜] L²(ν) →ₗ[𝕜] L²(μ ⊗ ν)` induced by it is an isometry
  (`MeasureTheory.Lp.tensorProdMulₗᵢ`). This needs only s-finite measures.
* Pointwise products of two Hilbert bases form a Hilbert basis of `L²(μ ⊗ ν)`
  (`HilbertBasis.prod`), so the range of `tensorProdMul` is dense
  (`MeasureTheory.Lp.denseRange_tensorProdMul`). The extension of the isometry to the completion
  has complete, hence closed, range, so it is onto.

No separability is assumed: the Hilbert bases may have any index type.

The same holds for functions with values in finite-dimensional inner product spaces `V` and `W`,
which is the form needed for sections of vector bundles read in frames: the unitary

`Completion (L²(μ; V) ⊗[𝕜] L²(ν; W)) ≃ₗᵢ[𝕜] L²(μ ⊗ ν; V ⊗[𝕜] W)`

sends `f ⊗ g` to the pointwise tensor product `(x, y) ↦ f x ⊗ g y`
(`MeasureTheory.Lp.completedTensorProdTmulEquiv`), where `V ⊗[𝕜] W` carries Mathlib's tensor inner
product. Fubini's theorem again gives the isometry (`MeasureTheory.Lp.inner_prodTmul`). For
density, a vector `h` orthogonal to every pointwise tensor product has scalar coordinates
`p ↦ ⟪d, h p⟫` against the vectors `d` of an orthonormal basis of `V ⊗[𝕜] W` built from bases of
`V` and `W`; each is orthogonal to every pointwise product `(x, y) ↦ f x * g y`, so it vanishes by
the scalar case, and hence so does `h` (`MeasureTheory.Lp.eq_zero_of_forall_inner_prodTmul`).
Transporting the Hilbert basis of the completed tensor product along this unitary gives the
product Hilbert basis `HilbertBasis.prodTmul` of `L²(μ ⊗ ν; V ⊗[𝕜] W)`, with vectors
`(x, y) ↦ b₁ i x ⊗ b₂ j y`.

## Main declarations

* `MeasureTheory.Lp.tensorProdMul`: the linear map `f ⊗ g ↦ (x, y) ↦ f x * g y` on the algebraic
  tensor product, with `MeasureTheory.Lp.inner_tensorProdMul` and
  `MeasureTheory.Lp.norm_tensorProdMul`.
* `MeasureTheory.Lp.tensorProdMulₗᵢ`: the same map as a linear isometry.
* `MeasureTheory.Lp.denseRange_tensorProdMul`: its range is dense for σ-finite measures.
* `MeasureTheory.Lp.completedTensorProdEquiv`: the unitary from the completed tensor product onto
  `L²(μ ⊗ ν)`, with its values `MeasureTheory.Lp.completedTensorProdEquiv_coe_tmul` on elementary
  tensors, their almost everywhere representatives
  `MeasureTheory.Lp.coeFn_completedTensorProdEquiv_coe_tmul`, and the inverse
  `MeasureTheory.Lp.completedTensorProdEquiv_symm_prodMul`.
* `MeasureTheory.Lp.eq_completedTensorProdEquiv_iff`: it is the only continuous linear map from
  the completed tensor product with these values on elementary tensors.
* `MeasureTheory.Lp.prodTmul`: the pointwise tensor product `(x, y) ↦ f x ⊗ g y` as a vector of
  `L²(μ ⊗ ν; V ⊗[𝕜] W)`, bundled as the bounded bilinear map `MeasureTheory.Lp.prodTmulL`, with
  `MeasureTheory.Lp.inner_prodTmul`, `MeasureTheory.Lp.norm_prodTmul` and the bound
  `MeasureTheory.Lp.norm_prodTmul_le`, which needs no finiteness of the measures.
* `MeasureTheory.Lp.tensorProdTmul`: the induced linear map on `L²(μ; V) ⊗[𝕜] L²(ν; W)`, with
  `MeasureTheory.Lp.inner_tensorProdTmul` and `MeasureTheory.Lp.norm_tensorProdTmul`, an
  isometry (`MeasureTheory.Lp.tensorProdTmulₗᵢ`) with dense range
  (`MeasureTheory.Lp.denseRange_tensorProdTmul`).
* `MeasureTheory.Lp.completedTensorProdTmulEquiv`: the vector-valued unitary, with
  `MeasureTheory.Lp.completedTensorProdTmulEquiv_coe_tmul`,
  `MeasureTheory.Lp.completedTensorProdTmulEquiv_symm_prodTmul` and the uniqueness statement
  `MeasureTheory.Lp.eq_completedTensorProdTmulEquiv_iff`.
* `HilbertBasis.prodTmul`: the product Hilbert basis of `L²(μ ⊗ ν; V ⊗[𝕜] W)`.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §II.4, Theorem II.10.
-/

public section

open MeasureTheory UniformSpace
open scoped TensorProduct

variable {𝕜 α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace MeasureTheory.Lp

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜]

/-- The linear map from the algebraic tensor product `L²(μ) ⊗[𝕜] L²(ν)` to `L²(μ ⊗ ν)` sending
`f ⊗ g` to the pointwise product `(x, y) ↦ f x * g y`. -/
noncomputable def tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  TensorProduct.lift (prodMulL 𝕜 (A := 𝕜) (μ := μ) (ν := ν)).toLinearMap₁₂

/-- On an elementary tensor, `tensorProdMul` is the pointwise product. -/
@[simp]
theorem tensorProdMul_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    tensorProdMul (F ⊗ₜ[𝕜] G) = prodMul F G := by
  simp [tensorProdMul]

end NontriviallyNormedField

variable [RCLike 𝕜] [SFinite μ] [SFinite ν]

/-- `tensorProdMul` preserves inner products: by Fubini's theorem the pointwise product turns the
tensor inner product `⟪f₁ ⊗ g₁, f₂ ⊗ g₂⟫ = ⟪f₁, f₂⟫ * ⟪g₁, g₂⟫` into the inner product of
`L²(μ ⊗ ν)`. -/
@[simp]
theorem inner_tensorProdMul (x y : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
    inner 𝕜 (tensorProdMul x) (tensorProdMul y) = inner 𝕜 x y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul F₁ G₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul F₂ G₂ => simp

/-- `tensorProdMul` as a linear isometry from the algebraic tensor product into `L²(μ ⊗ ν)`. -/
noncomputable def tensorProdMulₗᵢ : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  tensorProdMul.isometryOfInner inner_tensorProdMul

@[simp]
theorem coe_tensorProdMulₗᵢ :
    ⇑(tensorProdMulₗᵢ : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν)) = tensorProdMul := by
  rw [tensorProdMulₗᵢ, LinearMap.coe_isometryOfInner]

/-- `tensorProdMul` preserves norms. -/
@[simp]
theorem norm_tensorProdMul (x : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : ‖tensorProdMul x‖ = ‖x‖ := by
  simpa using tensorProdMulₗᵢ.norm_map x

/-- `tensorProdMul` is injective. -/
theorem tensorProdMul_injective :
    Function.Injective (tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν → Lp 𝕜 2 (μ.prod ν)) := by
  simpa using (tensorProdMulₗᵢ (𝕜 := 𝕜) (μ := μ) (ν := ν)).injective

omit [SFinite μ] [SFinite ν] in
/-- For σ-finite measures, finite sums of pointwise products `(x, y) ↦ f x * g y` are dense in
`L²(μ ⊗ ν)`: the range of `tensorProdMul` contains the span of the product Hilbert basis built
from any Hilbert bases of `L²(μ)` and `L²(ν)`. -/
theorem denseRange_tensorProdMul [SigmaFinite μ] [SigmaFinite ν] :
    DenseRange (tensorProdMul : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν → Lp 𝕜 2 (μ.prod ν)) := by
  obtain ⟨w₁, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  obtain ⟨w₂, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  have hspan : Submodule.span 𝕜 (Set.range (b₁.prod b₂)) ≤ LinearMap.range tensorProdMul := by
    rw [Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    exact ⟨b₁ ij.1 ⊗ₜ[𝕜] b₂ ij.2, by simp⟩
  have hdense : Dense (Submodule.span 𝕜 (Set.range (b₁.prod b₂)) : Set (Lp 𝕜 2 (μ.prod ν))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (b₁.prod b₂).dense_span
  simpa only [DenseRange, ← LinearMap.coe_range] using hdense.mono hspan

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **`L²` of a product measure is the completed Hilbert tensor product.** For σ-finite `μ` and
`ν`, the unitary from the completion of `L²(μ) ⊗[𝕜] L²(ν)` onto `L²(μ ⊗ ν)` sending `f ⊗ g` to the
pointwise product `(x, y) ↦ f x * g y`. -/
noncomputable def completedTensorProdEquiv :
    Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective _ <| tensorProdMulₗᵢ.fromCompletion_surjective_of_denseRange
    denseRange_tensorProdMul

/-- On the algebraic tensor product, `completedTensorProdEquiv` is `tensorProdMul`. -/
@[simp]
theorem completedTensorProdEquiv_coe (x : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
    completedTensorProdEquiv (x : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) = tensorProdMul x :=
  tensorProdMulₗᵢ.fromCompletion_apply_coe x

/-- `completedTensorProdEquiv` sends `f ⊗ g` to the pointwise product `(x, y) ↦ f x * g y`. -/
theorem completedTensorProdEquiv_coe_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    completedTensorProdEquiv ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
      Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) = prodMul F G := by
  simp

/-- The image of `f ⊗ g` under `completedTensorProdEquiv` is represented almost everywhere by
the pointwise product of representatives of `f` and `g`. -/
theorem coeFn_completedTensorProdEquiv_coe_tmul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    ⇑(completedTensorProdEquiv ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) :
      Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν))) =ᵐ[μ.prod ν] fun p ↦ F p.1 * G p.2 := by
  rw [completedTensorProdEquiv_coe_tmul]
  exact coeFn_prodMul F G

/-- The inverse of `completedTensorProdEquiv` sends the pointwise product
`(x, y) ↦ f x * g y` to `f ⊗ g`. -/
@[simp]
theorem completedTensorProdEquiv_symm_prodMul (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
    completedTensorProdEquiv.symm (prodMul F G) =
      ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedTensorProdEquiv_coe_tmul]

/-- **Uniqueness of the unitary.** A continuous linear map from the completed tensor product to
`L²(μ ⊗ ν)` is `completedTensorProdEquiv` exactly when it sends every `f ⊗ g` to the pointwise
product `(x, y) ↦ f x * g y`. -/
theorem eq_completedTensorProdEquiv_iff
    {T : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) →L[𝕜] Lp 𝕜 2 (μ.prod ν)} :
    T = completedTensorProdEquiv.toContinuousLinearEquiv.toContinuousLinearMap ↔
      ∀ (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν),
        T ((F ⊗ₜ[𝕜] G : Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν) : Completion (Lp 𝕜 2 μ ⊗[𝕜] Lp 𝕜 2 ν)) =
          prodMul F G := by
  refine ⟨fun h F G ↦ by simp [h], fun h ↦ ?_⟩
  -- Both maps extend `tensorProdMul` from the algebraic tensor product to its completion.
  refine (ContinuousLinearMap.fromCompletion_unique _ T fun x ↦ ?_).symm
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, Completion.coe_add, map_add, h₁, h₂]
  | tmul F G => simp [h F G]

end MeasureTheory.Lp

/-! ### Vector-valued functions -/

section VectorValued

variable [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

namespace MeasureTheory

variable (𝕜) in
/-- The pointwise tensor product `(x, y) ↦ f x ⊗ g y` of an `L²(μ; V)` function and an `L²(ν; W)`
function is `L²` for the product measure `μ ⊗ ν`. Neither measure needs to be s-finite. -/
theorem MemLp.tmul_prod {f : α → V} {g : β → W} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 ⊗ₜ[𝕜] g p.2) 2 (μ.prod ν) :=
  (hf.norm.mul_prod hg.norm).of_le
    ((TensorProduct.mkL 𝕜 V W).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable.comp_fst
      hg.aestronglyMeasurable.comp_snd)
    (.of_forall fun p ↦ by simp)

namespace Lp

variable (𝕜) in
/-- The pointwise tensor product `(x, y) ↦ F x ⊗ G y` of `F : L²(μ; V)` and `G : L²(ν; W)`, as a
vector of `L²(μ ⊗ ν; V ⊗ W)`. -/
noncomputable def prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) : Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  ((Lp.memLp F).tmul_prod 𝕜 (Lp.memLp G)).toLp _

variable (𝕜) in
/-- The `Lp` representative of `prodTmul 𝕜 F G` is the pointwise tensor product of the
representatives. -/
theorem coeFn_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ⇑(prodTmul 𝕜 F G) =ᵐ[μ.prod ν] fun p : α × β ↦ F p.1 ⊗ₜ[𝕜] G p.2 :=
  MemLp.coeFn_toLp _

/-- The norm of `prodTmul 𝕜 F G` is at most `‖F‖ * ‖G‖`, without finiteness assumptions on either
measure; for s-finite measures it is equal (`MeasureTheory.Lp.norm_prodTmul`). -/
theorem norm_prodTmul_le (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ‖prodTmul 𝕜 F G‖ ≤ ‖F‖ * ‖G‖ := by
  have hle : eLpNorm (prodTmul 𝕜 F G) 2 (μ.prod ν) ≤ eLpNorm F 2 μ * eLpNorm G 2 ν := by
    rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        ((Lp.aestronglyMeasurable F).norm.comp_fst.mul (Lp.aestronglyMeasurable G).norm.comp_snd)
        ((coeFn_prodTmul 𝕜 F G).mono fun p hp ↦ by simp [hp]),
      ← eLpNorm_norm (F : α → V), ← eLpNorm_norm (G : β → W)]
    · exact eLpNorm_mul_prod_le (Lp.aestronglyMeasurable F).norm (Lp.aestronglyMeasurable G).norm
    all_goals exact Lp.aestronglyMeasurable _
  simpa only [Lp.norm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) hle

/-- The pointwise tensor product is additive in its first argument. -/
@[simp]
theorem prodTmul_add_left (F₁ F₂ : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 (F₁ + F₂) G = prodTmul 𝕜 F₁ G + prodTmul 𝕜 F₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul 𝕜 (F₁ + F₂) G, coeFn_prodTmul 𝕜 F₁ G, coeFn_prodTmul 𝕜 F₂ G,
    Lp.coeFn_add (prodTmul 𝕜 F₁ G) (prodTmul 𝕜 F₂ G),
    TauCeti.ae_of_ae_fst (ν := ν) (Lp.coeFn_add F₁ F₂)] with p h h₁ h₂ hadd hF
  simp only [h, hadd, Pi.add_apply, h₁, h₂, hF, TensorProduct.add_tmul]

/-- The pointwise tensor product is homogeneous in its first argument. -/
@[simp]
theorem prodTmul_smul_left (c : 𝕜) (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 (c • F) G = c • prodTmul 𝕜 F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul 𝕜 (c • F) G, coeFn_prodTmul 𝕜 F G,
    Lp.coeFn_smul c (prodTmul 𝕜 F G),
    TauCeti.ae_of_ae_fst (ν := ν) (Lp.coeFn_smul c F)] with p h h₁ hsmul hF
  simp only [h, hsmul, Pi.smul_apply, h₁, hF, TensorProduct.smul_tmul']

/-- The pointwise tensor product is additive in its second argument. -/
@[simp]
theorem prodTmul_add_right (F : Lp V 2 μ) (G₁ G₂ : Lp W 2 ν) :
    prodTmul 𝕜 F (G₁ + G₂) = prodTmul 𝕜 F G₁ + prodTmul 𝕜 F G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul 𝕜 F (G₁ + G₂), coeFn_prodTmul 𝕜 F G₁, coeFn_prodTmul 𝕜 F G₂,
    Lp.coeFn_add (prodTmul 𝕜 F G₁) (prodTmul 𝕜 F G₂),
    TauCeti.ae_of_ae_snd (μ := μ) (Lp.coeFn_add G₁ G₂)] with p h h₁ h₂ hadd hG
  simp only [h, hadd, Pi.add_apply, h₁, h₂, hG, TensorProduct.tmul_add]

/-- The pointwise tensor product is homogeneous in its second argument. -/
@[simp]
theorem prodTmul_smul_right (c : 𝕜) (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 F (c • G) = c • prodTmul 𝕜 F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul 𝕜 F (c • G), coeFn_prodTmul 𝕜 F G,
    Lp.coeFn_smul c (prodTmul 𝕜 F G),
    TauCeti.ae_of_ae_snd (μ := μ) (Lp.coeFn_smul c G)] with p h h₁ hsmul hG
  simp only [h, hsmul, Pi.smul_apply, h₁, hG, TensorProduct.tmul_smul]

/-- The pointwise tensor product vanishes when its first argument does. -/
@[simp]
theorem prodTmul_zero_left (G : Lp W 2 ν) : prodTmul 𝕜 (0 : Lp V 2 μ) G = 0 := by
  rw [← zero_smul 𝕜 (0 : Lp V 2 μ), prodTmul_smul_left, zero_smul]

/-- The pointwise tensor product vanishes when its second argument does. -/
@[simp]
theorem prodTmul_zero_right (F : Lp V 2 μ) : prodTmul 𝕜 F (0 : Lp W 2 ν) = 0 := by
  rw [← zero_smul 𝕜 (0 : Lp W 2 ν), prodTmul_smul_right, zero_smul]

variable (𝕜) in
/-- **The pointwise tensor product as a bounded bilinear map.** `prodTmulL 𝕜 F G = prodTmul 𝕜 F G`,
of operator norm at most `1`; neither measure needs to be s-finite. -/
noncomputable def prodTmulL : Lp V 2 μ →L[𝕜] Lp W 2 ν →L[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (prodTmul 𝕜) prodTmul_add_left prodTmul_smul_left prodTmul_add_right
      prodTmul_smul_right)
    1 fun F G ↦ by simpa using norm_prodTmul_le F G

/-- Applying the bilinear map `prodTmulL` gives the pointwise tensor product. -/
@[simp]
theorem prodTmulL_apply (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmulL 𝕜 F G = prodTmul 𝕜 F G :=
  LinearMap.mkContinuous₂_apply _ _ _ _

/-- The bounded bilinear map `prodTmulL` has operator norm at most one. -/
theorem norm_prodTmulL_le : ‖prodTmulL 𝕜 (V := V) (W := W) (μ := μ) (ν := ν)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

variable [SFinite μ] [SFinite ν]

/-- **The tensor inner-product identity.** By Fubini's theorem the inner product of two pointwise
tensor products factors as `⟪F₁ ⊗ G₁, F₂ ⊗ G₂⟫ = ⟪F₁, F₂⟫ * ⟪G₁, G₂⟫`. -/
@[simp]
theorem inner_prodTmul (F₁ F₂ : Lp V 2 μ) (G₁ G₂ : Lp W 2 ν) :
    inner 𝕜 (prodTmul 𝕜 F₁ G₁) (prodTmul 𝕜 F₂ G₂) = inner 𝕜 F₁ F₂ * inner 𝕜 G₁ G₂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_prodTmul 𝕜 F₁ G₁, coeFn_prodTmul 𝕜 F₂ G₂] with p h₁ h₂
  rw [h₁, h₂, TensorProduct.inner_tmul]

/-- The pointwise tensor product is norm-multiplicative. -/
@[simp]
theorem norm_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) : ‖prodTmul 𝕜 F G‖ = ‖F‖ * ‖G‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact_mod_cast (by simpa only [inner_self_eq_norm_sq_to_K] using inner_prodTmul (𝕜 := 𝕜) F F G G :
    ((‖prodTmul 𝕜 F G‖ : ℝ) : 𝕜) ^ 2 = ((‖F‖ : ℝ) : 𝕜) ^ 2 * ((‖G‖ : ℝ) : 𝕜) ^ 2)


section Tensor

/-- The linear map from the algebraic tensor product `L²(μ; V) ⊗[𝕜] L²(ν; W)` to
`L²(μ ⊗ ν; V ⊗ W)` sending `f ⊗ g` to the pointwise tensor product `(x, y) ↦ f x ⊗ g y`. -/
noncomputable def tensorProdTmul : Lp V 2 μ ⊗[𝕜] Lp W 2 ν →ₗ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  TensorProduct.lift (prodTmulL 𝕜 (V := V) (W := W) (μ := μ) (ν := ν)).toLinearMap₁₂

omit [SFinite μ] [SFinite ν] in
/-- On an elementary tensor, `tensorProdTmul` is the pointwise tensor product. -/
@[simp]
theorem tensorProdTmul_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    tensorProdTmul (F ⊗ₜ[𝕜] G) = prodTmul 𝕜 F G := by
  simp [tensorProdTmul]

/-- `tensorProdTmul` preserves inner products. -/
@[simp]
theorem inner_tensorProdTmul (x y : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
    inner 𝕜 (tensorProdTmul x) (tensorProdTmul y) = inner 𝕜 x y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul F₁ G₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul F₂ G₂ => simp

/-- `tensorProdTmul` as a linear isometry from the algebraic tensor product into
`L²(μ ⊗ ν; V ⊗ W)`. -/
noncomputable def tensorProdTmulₗᵢ : Lp V 2 μ ⊗[𝕜] Lp W 2 ν →ₗᵢ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  (tensorProdTmul (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν)).isometryOfInner
    inner_tensorProdTmul

/-- The isometry `tensorProdTmulₗᵢ` is `tensorProdTmul`. -/
@[simp]
theorem coe_tensorProdTmulₗᵢ :
    ⇑(tensorProdTmulₗᵢ : Lp V 2 μ ⊗[𝕜] Lp W 2 ν →ₗᵢ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) =
      tensorProdTmul := by
  rw [tensorProdTmulₗᵢ, LinearMap.coe_isometryOfInner]

/-- `tensorProdTmul` preserves norms. -/
@[simp]
theorem norm_tensorProdTmul (x : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) : ‖tensorProdTmul x‖ = ‖x‖ := by
  simpa using tensorProdTmulₗᵢ.norm_map x

/-- `tensorProdTmul` is injective. -/
theorem tensorProdTmul_injective :
    Function.Injective
      (tensorProdTmul : Lp V 2 μ ⊗[𝕜] Lp W 2 ν → Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) := by
  simpa using (tensorProdTmulₗᵢ (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν)).injective

omit [SFinite μ] [SFinite ν] in
/-- **Pointwise tensor products are total.** For σ-finite measures and finite-dimensional `V` and
`W`, a vector of `L²(μ ⊗ ν; V ⊗ W)` orthogonal to every pointwise tensor product
`(x, y) ↦ f x ⊗ g y` vanishes. -/
theorem eq_zero_of_forall_inner_prodTmul [SigmaFinite μ] [SigmaFinite ν] [FiniteDimensional 𝕜 V]
    [FiniteDimensional 𝕜 W] {h : Lp (V ⊗[𝕜] W) 2 (μ.prod ν)}
    (hh : ∀ (F : Lp V 2 μ) (G : Lp W 2 ν), inner 𝕜 (prodTmul 𝕜 F G) h = 0) : h = 0 := by
  set b := (stdOrthonormalBasis 𝕜 V).tensorProduct (stdOrthonormalBasis 𝕜 W)
  -- Each coordinate `p ↦ ⟪b ij, h p⟫` is a scalar `L²` function orthogonal to every pointwise
  -- product `(x, y) ↦ f x * g y`: pair `h` with the tensor of `f • b ij.1` and `g • b ij.2`.
  have hcoord (ij) : ∀ᵐ p ∂(μ.prod ν), inner 𝕜 (b ij) (h p) = 0 := by
    set e₁ := ContinuousLinearMap.toSpanSingleton 𝕜 (stdOrthonormalBasis 𝕜 V ij.1)
    set e₂ := ContinuousLinearMap.toSpanSingleton 𝕜 (stdOrthonormalBasis 𝕜 W ij.2)
    have hz (F : Lp 𝕜 2 μ) (G : Lp 𝕜 2 ν) :
        inner 𝕜 (prodMul F G) ((innerSL 𝕜 (b ij)).compLp h) = 0 := by
      rw [← hh (e₁.compLp F) (e₂.compLp G), L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_prodMul F G, coeFn_prodTmul 𝕜 (e₁.compLp F) (e₂.compLp G),
        (innerSL 𝕜 (b ij)).coeFn_compLp h, TauCeti.ae_of_ae_fst (ν := ν) (e₁.coeFn_compLp F),
        TauCeti.ae_of_ae_snd (μ := μ) (e₂.coeFn_compLp G)] with p h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₂, h₃, h₄, h₅]
      simp only [e₁, e₂, ContinuousLinearMap.toSpanSingleton_apply,
        TensorProduct.smul_tmul_smul, inner_smul_left, innerSL_apply_apply, RCLike.inner_apply,
        map_mul, b, OrthonormalBasis.tensorProduct_apply']
      ring
    have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero ((innerSL 𝕜 (b ij)).compLp h)
      (by norm_num) (by norm_num)
      (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs.ne)
      (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner hz s hs hs')
    filter_upwards [hae, (innerSL 𝕜 (b ij)).coeFn_compLp h] with p hp hφ
    simpa using hφ.symm.trans hp
  rw [Lp.ext_iff]
  filter_upwards [ae_all_iff.2 hcoord, Lp.coeFn_zero (V ⊗[𝕜] W) 2 (μ.prod ν)] with p hp hz
  rw [hz, Pi.zero_apply, ← b.sum_repr' (h p)]
  simp [hp]

omit [SFinite μ] [SFinite ν] in
/-- For σ-finite measures and finite-dimensional `V` and `W`, finite sums of pointwise tensor
products `(x, y) ↦ f x ⊗ g y` are dense in `L²(μ ⊗ ν; V ⊗ W)`. -/
theorem denseRange_tensorProdTmul [SigmaFinite μ] [SigmaFinite ν] [FiniteDimensional 𝕜 V]
    [FiniteDimensional 𝕜 W] :
    DenseRange (tensorProdTmul : Lp V 2 μ ⊗[𝕜] Lp W 2 ν → Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) := by
  have := FiniteDimensional.completeSpace 𝕜 (V ⊗[𝕜] W)
  have hbot :
      (LinearMap.range (tensorProdTmul (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν)))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun h hh ↦ eq_zero_of_forall_inner_prodTmul fun F G ↦ by
      rw [← tensorProdTmul_tmul]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hh
  simpa only [DenseRange, ← LinearMap.coe_range] using
    Submodule.dense_iff_topologicalClosure_eq_top.2 (Submodule.topologicalClosure_eq_top_iff.2 hbot)

variable [SigmaFinite μ] [SigmaFinite ν] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]

/-- **Vector-valued `L²` of a product measure is the completed Hilbert tensor product.** For
σ-finite `μ` and `ν` and finite-dimensional inner product spaces `V` and `W`, the unitary from the
completion of `L²(μ; V) ⊗[𝕜] L²(ν; W)` onto `L²(μ ⊗ ν; V ⊗ W)` sending `f ⊗ g` to the pointwise
tensor product `(x, y) ↦ f x ⊗ g y`. -/
noncomputable def completedTensorProdTmulEquiv :
    Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν) ≃ₗᵢ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective _ <| tensorProdTmulₗᵢ.fromCompletion_surjective_of_denseRange
    denseRange_tensorProdTmul

/-- On the algebraic tensor product, `completedTensorProdTmulEquiv` is `tensorProdTmul`. -/
@[simp]
theorem completedTensorProdTmulEquiv_coe (x : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
    completedTensorProdTmulEquiv (x : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) = tensorProdTmul x :=
  tensorProdTmulₗᵢ.fromCompletion_apply_coe x

/-- `completedTensorProdTmulEquiv` sends `f ⊗ g` to the pointwise tensor product
`(x, y) ↦ f x ⊗ g y`. -/
theorem completedTensorProdTmulEquiv_coe_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    completedTensorProdTmulEquiv ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
      Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) = prodTmul 𝕜 F G := by
  simp

/-- The image of `f ⊗ g` under `completedTensorProdTmulEquiv` is represented almost everywhere by
the pointwise tensor product of representatives of `f` and `g`. -/
theorem coeFn_completedTensorProdTmulEquiv_coe_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ⇑(completedTensorProdTmulEquiv ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
      Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν))) =ᵐ[μ.prod ν] fun p ↦ F p.1 ⊗ₜ[𝕜] G p.2 := by
  rw [completedTensorProdTmulEquiv_coe_tmul]
  exact coeFn_prodTmul 𝕜 F G

/-- The inverse of `completedTensorProdTmulEquiv` sends the pointwise tensor product
`(x, y) ↦ f x ⊗ g y` to `f ⊗ g`. -/
@[simp]
theorem completedTensorProdTmulEquiv_symm_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    completedTensorProdTmulEquiv.symm (prodTmul 𝕜 F G) =
      ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedTensorProdTmulEquiv_coe_tmul]

/-- **Uniqueness of the unitary.** A continuous linear map from the completed tensor product to
`L²(μ ⊗ ν; V ⊗ W)` is `completedTensorProdTmulEquiv` exactly when it sends every `f ⊗ g` to the
pointwise tensor product `(x, y) ↦ f x ⊗ g y`. -/
theorem eq_completedTensorProdTmulEquiv_iff
    {T : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν) →L[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν)} :
    T = completedTensorProdTmulEquiv.toContinuousLinearEquiv.toContinuousLinearMap ↔
      ∀ (F : Lp V 2 μ) (G : Lp W 2 ν),
        T ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) =
          prodTmul 𝕜 F G := by
  refine ⟨fun h F G ↦ by simp [h], fun h ↦ ?_⟩
  refine (ContinuousLinearMap.fromCompletion_unique _ T fun x ↦ ?_).symm
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, Completion.coe_add, map_add, h₁, h₂]
  | tmul F G => simp [h F G]

end Tensor

end Lp

end MeasureTheory

namespace HilbertBasis

open MeasureTheory

variable [SigmaFinite μ] [SigmaFinite ν] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  {ι₁ ι₂ : Type*}

/-- **The product Hilbert basis of vector-valued `L²`.** For Hilbert bases `b₁` of `L²(μ; V)` and
`b₂` of `L²(ν; W)`, the pointwise tensor products `(x, y) ↦ b₁ i x ⊗ b₂ j y` form a Hilbert basis
of `L²(μ ⊗ ν; V ⊗ W)`, indexed by `ι₁ × ι₂`. -/
noncomputable def prodTmul (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν)) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) :=
  (b₁.tensorProduct b₂).mapₗᵢ Lp.completedTensorProdTmulEquiv

/-- The vector of `HilbertBasis.prodTmul` at `ij` is the pointwise tensor product of the
corresponding factor vectors. -/
@[simp]
theorem prodTmul_apply (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν))
    (ij : ι₁ × ι₂) : b₁.prodTmul b₂ ij = Lp.prodTmul 𝕜 (b₁ ij.1) (b₂ ij.2) := by
  rw [prodTmul, mapₗᵢ_apply, tensorProduct_apply', Lp.completedTensorProdTmulEquiv_coe_tmul]

/-- The vector of `HilbertBasis.prodTmul` at `ij` is a.e. the pointwise tensor product of its
factors. -/
theorem coeFn_prodTmul (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν))
    (ij : ι₁ × ι₂) :
    ⇑(b₁.prodTmul b₂ ij) =ᵐ[μ.prod ν] fun q : α × β ↦ b₁ ij.1 q.1 ⊗ₜ[𝕜] b₂ ij.2 q.2 := by
  rw [prodTmul_apply]
  exact Lp.coeFn_prodTmul 𝕜 _ _

end HilbertBasis

end VectorValued
