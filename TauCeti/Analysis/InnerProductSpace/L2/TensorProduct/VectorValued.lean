/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis

/-!
# Vector-valued `L²` of a product measure is the completed Hilbert tensor product

Let `V` and `W` be finite-dimensional inner product spaces over `𝕜` (`ℝ` or `ℂ`), and give
`V ⊗[𝕜] W` Mathlib's tensor inner product `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ * ⟪w, w'⟫`. For σ-finite
measures `μ` and `ν` there is a unique unitary

`Completion (L²(μ; V) ⊗[𝕜] L²(ν; W)) ≃ₗᵢ[𝕜] L²(μ ⊗ ν; V ⊗[𝕜] W)`

sending each elementary tensor `f ⊗ g` to the class of the pointwise tensor
`(x, y) ↦ f x ⊗ g y` (`MeasureTheory.Lp.completedTensorProdTmulEquiv`). This is the vector-valued
form of the scalar unitary `MeasureTheory.Lp.completedTensorProdEquiv`, and the form in which it
applies to sections of vector bundles: a measurable isometric frame of a Hermitian vector bundle
identifies its `L²` sections with `L²` functions valued in the model fibre, and the fibre of an
external tensor product `E ⊠ F` over `(x, y)` is `E_x ⊗ F_y`. Consequently, if `(uᵢ)` and `(vⱼ)`
are Hilbert bases of `L²(μ; V)` and `L²(ν; W)`, for instance eigenbases of elliptic operators on
two compact manifolds read in frames, then the pointwise tensors `(x, y) ↦ uᵢ x ⊗ vⱼ y` form a
Hilbert basis of `L²(μ ⊗ ν; V ⊗[𝕜] W)` (`HilbertBasis.prodTmul`): the product eigen-expansions are
complete.

The construction follows the scalar one.

* The pointwise tensor `(x, y) ↦ f x ⊗ g y` of `f ∈ L²(μ; V)` and `g ∈ L²(ν; W)` is square
  integrable for `μ ⊗ ν`, since `‖f x ⊗ g y‖ = ‖f x‖ * ‖g y‖`; this gives the bounded bilinear map
  `MeasureTheory.Lp.prodTmulL`, with no finiteness assumption on the measures. For s-finite
  measures Fubini's theorem turns the tensor inner product into the inner product of
  `L²(μ ⊗ ν; V ⊗[𝕜] W)` (`MeasureTheory.Lp.inner_prodTmul`), so the induced linear map
  `MeasureTheory.Lp.tensorProdTmul` on the algebraic tensor product is an isometry.
* Elementary tensors are total (`MeasureTheory.Lp.eq_zero_of_forall_inner_prodTmul`). Let `h` be
  orthogonal to every pointwise tensor, and let `eₖ = bᵢ ⊗ cⱼ` run through the tensor products of
  orthonormal bases of `V` and `W`. Testing `h` against `(x, y) ↦ (φ x • bᵢ) ⊗ (ψ y • cⱼ)` shows
  that the scalar function `p ↦ ⟪eₖ, h p⟫` is orthogonal to every pointwise product
  `(x, y) ↦ φ x * ψ y`, so it vanishes by the scalar density theorem
  `MeasureTheory.Lp.denseRange_tensorProdMul`. Since the `eₖ` form an orthonormal basis of
  `V ⊗[𝕜] W`, the function `h` vanishes almost everywhere.
* Hence the range of `tensorProdTmul` is dense, and the extension of the isometry to the
  completion, whose range is complete, is onto.

Finite dimension is what makes `V ⊗[𝕜] W` complete. For infinite-dimensional Hilbert spaces the
algebraic tensor product is not complete, nor is `L²` with values in it, while the completion on
the left is.

## Main declarations

* `MeasureTheory.Lp.prodTmul`: the pointwise tensor `(x, y) ↦ f x ⊗ g y` as an element of
  `L²(μ ⊗ ν; V ⊗[𝕜] W)`, with `MeasureTheory.Lp.coeFn_prodTmul`,
  `MeasureTheory.Lp.inner_prodTmul` and `MeasureTheory.Lp.norm_prodTmul`.
* `MeasureTheory.Lp.prodTmulL`: the same as a bounded bilinear map of norm at most `1`.
* `MeasureTheory.Lp.tensorProdTmul`: the induced linear map on the algebraic tensor product,
  an isometry (`MeasureTheory.Lp.inner_tensorProdTmul`) with dense range
  (`MeasureTheory.Lp.denseRange_tensorProdTmul`).
* `MeasureTheory.Lp.completedTensorProdTmulEquiv`: the unitary from the completed tensor product
  onto `L²(μ ⊗ ν; V ⊗[𝕜] W)`, characterized by its values on elementary tensors
  (`MeasureTheory.Lp.eq_completedTensorProdTmulEquiv_iff`).
* `HilbertBasis.prodTmul`: the Hilbert basis of pointwise tensors of two Hilbert bases.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press, 1980, §II.4, Theorem II.10 and the example following it
  (`L²(M₁, μ₁; H) ≅ L²(M₁, μ₁) ⊗ H`).
-/

public section

open MeasureTheory UniformSpace
open scoped TensorProduct

variable {𝕜 α β V W : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

namespace MeasureTheory

/-- The pointwise tensor `(x, y) ↦ f x ⊗ g y` of an `L²(μ)` function and an `L²(ν)` function is
`L²` for the product measure `μ ⊗ ν`. -/
theorem MemLp.tmul_prod {f : α → V} {g : β → W} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun p : α × β ↦ f p.1 ⊗ₜ[𝕜] g p.2) 2 (μ.prod ν) :=
  (hf.norm.mul_prod hg.norm).congr_norm
    ((TensorProduct.mkL 𝕜 V W).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable.comp_fst
      hg.aestronglyMeasurable.comp_snd)
    (.of_forall fun p ↦ by simp)

namespace Lp

/-! ### The pointwise tensor -/

variable (𝕜) in
/-- The pointwise tensor `(x, y) ↦ F x ⊗ G y` of `F : L²(μ; V)` and `G : L²(ν; W)`, as a vector of
`L²(μ ⊗ ν; V ⊗[𝕜] W)`. The scalar field is explicit, as in `TensorProduct.tmul`, since `F` and `G`
do not determine it. -/
noncomputable def prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) : Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  ((Lp.memLp F).tmul_prod (Lp.memLp G)).toLp _

/-- The `Lp` representative of `prodTmul 𝕜 F G` is the pointwise tensor of the representatives. -/
theorem coeFn_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ⇑(prodTmul 𝕜 F G) =ᵐ[μ.prod ν] fun p : α × β ↦ F p.1 ⊗ₜ[𝕜] G p.2 :=
  MemLp.coeFn_toLp _

/-- The norm of a pointwise tensor is at most the product of the norms of its factors, without
finiteness assumptions on either measure. -/
theorem norm_prodTmul_le (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ‖prodTmul 𝕜 F G‖ ≤ ‖F‖ * ‖G‖ := by
  rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _),
    eLpNorm_congr_ae (g := fun p : α × β ↦ ‖F p.1‖ * ‖G p.2‖)
      (by filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) F G] with p hp; simp [hp])]
  have h := eLpNorm_mul_prod_le (p := 2) (Lp.aestronglyMeasurable F).norm
    (Lp.aestronglyMeasurable G).norm
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable F), eLpNorm_norm _ (Lp.aestronglyMeasurable G)]
    at h
  simpa only [ENNReal.toReal_mul, ← Lp.norm_def] using ENNReal.toReal_mono (by finiteness) h

/-- The pointwise tensor is additive in its first argument. -/
theorem prodTmul_add_left (F₁ F₂ : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 (F₁ + F₂) G = prodTmul 𝕜 F₁ G + prodTmul 𝕜 F₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) (F₁ + F₂) G, coeFn_prodTmul (𝕜 := 𝕜) F₁ G,
    coeFn_prodTmul (𝕜 := 𝕜) F₂ G, Lp.coeFn_add (prodTmul 𝕜 F₁ G) (prodTmul 𝕜 F₂ G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_add F₁ F₂)] with p h h₁ h₂ hadd hF
  simp only [h, hadd, Pi.add_apply, h₁, h₂, hF, TensorProduct.add_tmul]

/-- The pointwise tensor is additive in its second argument. -/
theorem prodTmul_add_right (F : Lp V 2 μ) (G₁ G₂ : Lp W 2 ν) :
    prodTmul 𝕜 F (G₁ + G₂) = prodTmul 𝕜 F G₁ + prodTmul 𝕜 F G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) F (G₁ + G₂), coeFn_prodTmul (𝕜 := 𝕜) F G₁,
    coeFn_prodTmul (𝕜 := 𝕜) F G₂, Lp.coeFn_add (prodTmul 𝕜 F G₁) (prodTmul 𝕜 F G₂),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_add G₁ G₂)] with p h h₁ h₂ hadd hG
  simp only [h, hadd, Pi.add_apply, h₁, h₂, hG, TensorProduct.tmul_add]

/-- The pointwise tensor is homogeneous in its first argument. -/
theorem prodTmul_smul_left (c : 𝕜) (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 (c • F) G = c • prodTmul 𝕜 F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) (c • F) G, coeFn_prodTmul (𝕜 := 𝕜) F G,
    Lp.coeFn_smul c (prodTmul 𝕜 F G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_smul c F)] with p h h₁ hsmul hF
  simp only [h, hsmul, Pi.smul_apply, h₁, hF, TensorProduct.smul_tmul']

/-- The pointwise tensor is homogeneous in its second argument. -/
theorem prodTmul_smul_right (c : 𝕜) (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmul 𝕜 F (c • G) = c • prodTmul 𝕜 F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) F (c • G), coeFn_prodTmul (𝕜 := 𝕜) F G,
    Lp.coeFn_smul c (prodTmul 𝕜 F G),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_smul c G)] with p h h₁ hsmul hG
  simp only [h, hsmul, Pi.smul_apply, h₁, hG, TensorProduct.tmul_smul]

/-- The pointwise tensor vanishes when its first argument does. -/
@[simp]
theorem prodTmul_zero_left (G : Lp W 2 ν) : prodTmul 𝕜 (0 : Lp V 2 μ) G = 0 := by
  rw [← zero_smul 𝕜 (0 : Lp V 2 μ), prodTmul_smul_left, zero_smul]

/-- The pointwise tensor vanishes when its second argument does. -/
@[simp]
theorem prodTmul_zero_right (F : Lp V 2 μ) : prodTmul 𝕜 F (0 : Lp W 2 ν) = 0 := by
  rw [← zero_smul 𝕜 (0 : Lp W 2 ν), prodTmul_smul_right, zero_smul]

/-- **The pointwise tensor as a bounded bilinear map.** `prodTmulL F G = prodTmul 𝕜 F G`, packaged
so that either factor can be fixed. Its operator norm is at most `1`; neither measure needs to be
s-finite. -/
noncomputable def prodTmulL : Lp V 2 μ →L[𝕜] Lp W 2 ν →L[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (prodTmul 𝕜) prodTmul_add_left prodTmul_smul_left prodTmul_add_right
      prodTmul_smul_right)
    1 fun F G ↦ by simpa using norm_prodTmul_le F G

/-- Applying the bilinear map `prodTmulL` gives the pointwise tensor. -/
@[simp]
theorem prodTmulL_apply (F : Lp V 2 μ) (G : Lp W 2 ν) :
    prodTmulL (𝕜 := 𝕜) F G = prodTmul 𝕜 F G :=
  LinearMap.mkContinuous₂_apply _ _ _ _

/-- The bilinear map `prodTmulL` has operator norm at most one. -/
theorem norm_prodTmulL_le : ‖prodTmulL (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The linear map from the algebraic tensor product `L²(μ; V) ⊗[𝕜] L²(ν; W)` to
`L²(μ ⊗ ν; V ⊗[𝕜] W)` sending `f ⊗ g` to the pointwise tensor `(x, y) ↦ f x ⊗ g y`. -/
noncomputable def tensorProdTmul :
    Lp V 2 μ ⊗[𝕜] Lp W 2 ν →ₗ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  TensorProduct.lift (prodTmulL (𝕜 := 𝕜) (μ := μ) (ν := ν)).toLinearMap₁₂

/-- On an elementary tensor, `tensorProdTmul` is the pointwise tensor. -/
@[simp]
theorem tensorProdTmul_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    tensorProdTmul (F ⊗ₜ[𝕜] G) = prodTmul 𝕜 F G := by
  simp [tensorProdTmul]

/-- Testing against the pointwise tensor of `φ • v` and `ψ • w` reads the coordinate of a vector
of `L²(μ ⊗ ν; V ⊗[𝕜] W)` along `v ⊗ w`: it is the scalar inner product of the pointwise product
of `φ` and `ψ` with `p ↦ ⟪v ⊗ w, h p⟫`. -/
private theorem inner_prodTmul_toSpanSingleton (φ : Lp 𝕜 2 μ) (ψ : Lp 𝕜 2 ν) (v : V) (w : W)
    (h : Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) :
    inner 𝕜 (prodTmul 𝕜 ((ContinuousLinearMap.toSpanSingleton 𝕜 v).compLp φ)
        ((ContinuousLinearMap.toSpanSingleton 𝕜 w).compLp ψ)) h =
      inner 𝕜 (prodMul φ ψ) ((innerSL 𝕜 (v ⊗ₜ[𝕜] w)).compLp h) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) ((ContinuousLinearMap.toSpanSingleton 𝕜 v).compLp φ)
      ((ContinuousLinearMap.toSpanSingleton 𝕜 w).compLp ψ), coeFn_prodMul φ ψ,
    ContinuousLinearMap.coeFn_compLp (innerSL 𝕜 (v ⊗ₜ[𝕜] w)) h,
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton 𝕜 v) φ),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton 𝕜 w) ψ)]
    with p hT hM hh hφ hψ
  rw [hT, hM, hh, hφ, hψ]
  simp [← TensorProduct.smul_tmul', inner_smul_left, RCLike.inner_apply, mul_comm, mul_left_comm]

section SFinite

variable [SFinite μ] [SFinite ν]

/-- **The tensor inner-product identity.** By Fubini's theorem, the inner product of two pointwise
tensors in `L²(μ ⊗ ν; V ⊗[𝕜] W)` is the product of the inner products of the factors. -/
@[simp]
theorem inner_prodTmul (F₁ F₂ : Lp V 2 μ) (G₁ G₂ : Lp W 2 ν) :
    inner 𝕜 (prodTmul 𝕜 F₁ G₁) (prodTmul 𝕜 F₂ G₂) = inner 𝕜 F₁ F₂ * inner 𝕜 G₁ G₂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_prodTmul (𝕜 := 𝕜) F₁ G₁, coeFn_prodTmul (𝕜 := 𝕜) F₂ G₂] with p h₁ h₂
  rw [h₁, h₂, TensorProduct.inner_tmul]

/-- The pointwise tensor is norm-multiplicative. -/
@[simp]
theorem norm_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ‖prodTmul 𝕜 F G‖ = ‖F‖ * ‖G‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact_mod_cast (by simpa only [inner_self_eq_norm_sq_to_K] using inner_prodTmul (𝕜 := 𝕜) F F G G :
    ((‖prodTmul 𝕜 F G‖ : ℝ) : 𝕜) ^ 2 = ((‖F‖ : ℝ) : 𝕜) ^ 2 * ((‖G‖ : ℝ) : 𝕜) ^ 2)

/-! ### The isometry on the algebraic tensor product -/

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
`L²(μ ⊗ ν; V ⊗[𝕜] W)`. -/
noncomputable def tensorProdTmulₗᵢ :
    Lp V 2 μ ⊗[𝕜] Lp W 2 ν →ₗᵢ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  (tensorProdTmul (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν)).isometryOfInner
    inner_tensorProdTmul

/-- The linear isometry `tensorProdTmulₗᵢ` is the linear map `tensorProdTmul`. -/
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

end SFinite

variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [SigmaFinite μ] [SigmaFinite ν]

/-! ### Elementary tensors are total -/

/-- **Elementary tensors are total.** For finite-dimensional `V` and `W` and σ-finite measures, a
vector of `L²(μ ⊗ ν; V ⊗[𝕜] W)` orthogonal to every pointwise tensor `(x, y) ↦ F x ⊗ G y` is
zero. -/
theorem eq_zero_of_forall_inner_prodTmul {h : Lp (V ⊗[𝕜] W) 2 (μ.prod ν)}
    (hh : ∀ (F : Lp V 2 μ) (G : Lp W 2 ν), inner 𝕜 (prodTmul 𝕜 F G) h = 0) : h = 0 := by
  let b := (stdOrthonormalBasis 𝕜 V).tensorProduct (stdOrthonormalBasis 𝕜 W)
  -- Each coordinate `p ↦ ⟪b k, h p⟫` is orthogonal to the dense pointwise products, so it is `0`.
  have hcoord (k) : (innerSL 𝕜 (b k)).compLp h = 0 := by
    refine (denseRange_tensorProdMul (𝕜 := 𝕜) (μ := μ) (ν := ν)).eq_zero_of_inner_right 𝕜 ?_
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
    | tmul φ ψ =>
      rw [tensorProdMul_tmul, OrthonormalBasis.tensorProduct_apply', ←
        inner_prodTmul_toSpanSingleton]
      exact hh _ _
  have hae : ∀ᵐ p ∂(μ.prod ν), ∀ k, inner 𝕜 (b k) (h p) = 0 := by
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL 𝕜 (b k)) h,
      (Lp.ext_iff.1 (hcoord k)).trans (Lp.coeFn_zero 𝕜 2 (μ.prod ν))] with p hp hz
    rw [← innerSL_apply_apply, ← hp, hz, Pi.zero_apply]
  rw [Lp.ext_iff]
  filter_upwards [hae, Lp.coeFn_zero (V ⊗[𝕜] W) 2 (μ.prod ν)] with p hp hz
  rw [hz, Pi.zero_apply, ← b.sum_repr' (h p)]
  simp [hp]

/-! ### The unitary from the completed tensor product -/

/-- For finite-dimensional `V` and `W` and σ-finite measures, finite sums of pointwise tensors
`(x, y) ↦ f x ⊗ g y` are dense in `L²(μ ⊗ ν; V ⊗[𝕜] W)`. -/
theorem denseRange_tensorProdTmul :
    DenseRange (tensorProdTmul : Lp V 2 μ ⊗[𝕜] Lp W 2 ν → Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) := by
  have hbot : (LinearMap.range (tensorProdTmul (𝕜 := 𝕜) (V := V) (W := W) (μ := μ)
      (ν := ν)))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun h hh ↦ eq_zero_of_forall_inner_prodTmul fun F G ↦ by
      simpa using Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self tensorProdTmul (F ⊗ₜ[𝕜] G)) hh
  simpa only [DenseRange, ← LinearMap.coe_range] using
    Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 hbot)

/-- **Vector-valued `L²` of a product measure is the completed Hilbert tensor product.** For
finite-dimensional `V` and `W` and σ-finite `μ` and `ν`, the unitary from the completion of
`L²(μ; V) ⊗[𝕜] L²(ν; W)` onto `L²(μ ⊗ ν; V ⊗[𝕜] W)` sending `f ⊗ g` to the pointwise tensor
`(x, y) ↦ f x ⊗ g y`. -/
noncomputable def completedTensorProdTmulEquiv :
    Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν) ≃ₗᵢ[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective _ <| tensorProdTmulₗᵢ.fromCompletion_surjective_of_denseRange <|
    coe_tensorProdTmulₗᵢ (𝕜 := 𝕜) (V := V) (W := W) (μ := μ) (ν := ν) ▸ denseRange_tensorProdTmul

/-- On the algebraic tensor product, `completedTensorProdTmulEquiv` is `tensorProdTmul`. -/
@[simp]
theorem completedTensorProdTmulEquiv_coe (x : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
    completedTensorProdTmulEquiv (x : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) = tensorProdTmul x :=
  (tensorProdTmulₗᵢ.fromCompletion_apply_coe x).trans (by rw [coe_tensorProdTmulₗᵢ])

/-- `completedTensorProdTmulEquiv` sends `f ⊗ g` to the pointwise tensor `(x, y) ↦ f x ⊗ g y`. -/
theorem completedTensorProdTmulEquiv_coe_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    completedTensorProdTmulEquiv ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
      Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) = prodTmul 𝕜 F G := by
  simp

/-- The image of `f ⊗ g` under `completedTensorProdTmulEquiv` is represented almost everywhere
by the pointwise tensor of representatives of `f` and `g`. -/
theorem coeFn_completedTensorProdTmulEquiv_coe_tmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    ⇑(completedTensorProdTmulEquiv ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) :
      Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν))) =ᵐ[μ.prod ν] fun p ↦ F p.1 ⊗ₜ[𝕜] G p.2 := by
  rw [completedTensorProdTmulEquiv_coe_tmul]
  exact coeFn_prodTmul F G

/-- The inverse of `completedTensorProdTmulEquiv` sends the pointwise tensor
`(x, y) ↦ f x ⊗ g y` to `f ⊗ g`. -/
@[simp]
theorem completedTensorProdTmulEquiv_symm_prodTmul (F : Lp V 2 μ) (G : Lp W 2 ν) :
    completedTensorProdTmulEquiv.symm (prodTmul 𝕜 F G) =
      ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedTensorProdTmulEquiv_coe_tmul]

/-- **Uniqueness of the unitary.** A continuous linear map from the completed tensor product to
`L²(μ ⊗ ν; V ⊗[𝕜] W)` is `completedTensorProdTmulEquiv` exactly when it sends every `f ⊗ g` to
the pointwise tensor `(x, y) ↦ f x ⊗ g y`. -/
theorem eq_completedTensorProdTmulEquiv_iff
    {T : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν) →L[𝕜] Lp (V ⊗[𝕜] W) 2 (μ.prod ν)} :
    T = completedTensorProdTmulEquiv.toContinuousLinearEquiv.toContinuousLinearMap ↔
      ∀ (F : Lp V 2 μ) (G : Lp W 2 ν),
        T ((F ⊗ₜ[𝕜] G : Lp V 2 μ ⊗[𝕜] Lp W 2 ν) : Completion (Lp V 2 μ ⊗[𝕜] Lp W 2 ν)) =
          prodTmul 𝕜 F G := by
  refine ⟨fun h F G ↦ by simp [h], fun h ↦ ?_⟩
  -- Both maps extend `tensorProdTmul` from the algebraic tensor product to its completion.
  refine (ContinuousLinearMap.fromCompletion_unique _ T fun x ↦ ?_).symm
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, Completion.coe_add, map_add, h₁, h₂]
  | tmul F G => simp [h F G]

end Lp

end MeasureTheory

namespace HilbertBasis

open MeasureTheory.Lp

variable [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [SigmaFinite μ] [SigmaFinite ν]
  {ι₁ ι₂ : Type*}

/-- **The product Hilbert basis.** For finite-dimensional `V` and `W` and σ-finite `μ` and `ν`,
the pointwise tensors `(x, y) ↦ b₁ i x ⊗ b₂ j y` of Hilbert bases of `L²(μ; V)` and `L²(ν; W)`
form a Hilbert basis of `L²(μ ⊗ ν; V ⊗[𝕜] W)`, indexed by the product of the index types. -/
noncomputable def prodTmul (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ))
    (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν)) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (Lp (V ⊗[𝕜] W) 2 (μ.prod ν)) :=
  (b₁.tensorProduct b₂).mapₗᵢ completedTensorProdTmulEquiv

/-- The vector of `HilbertBasis.prodTmul` at `(i, j)` is the pointwise tensor of the corresponding
factor vectors. -/
@[simp]
theorem prodTmul_apply (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν))
    (ij : ι₁ × ι₂) : b₁.prodTmul b₂ ij = MeasureTheory.Lp.prodTmul 𝕜 (b₁ ij.1) (b₂ ij.2) := by
  rw [prodTmul, mapₗᵢ_apply, tensorProduct_apply', completedTensorProdTmulEquiv_coe_tmul]

/-- The vector of `HilbertBasis.prodTmul` at `(i, j)` is represented almost everywhere by the
pointwise tensor of representatives of the factor vectors. -/
theorem coeFn_prodTmul (b₁ : HilbertBasis ι₁ 𝕜 (Lp V 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp W 2 ν))
    (ij : ι₁ × ι₂) :
    ⇑(b₁.prodTmul b₂ ij) =ᵐ[μ.prod ν] fun q : α × β ↦ b₁ ij.1 q.1 ⊗ₜ[𝕜] b₂ ij.2 q.2 := by
  rw [prodTmul_apply]
  exact MeasureTheory.Lp.coeFn_prodTmul _ _

end HilbertBasis
