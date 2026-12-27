/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.TensorProduct.VectorValued
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian
public import TauCeti.MeasureTheory.Function.LpSection.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# `L²` sections of an external tensor product

Let `V → M` and `W → N` be finite-rank vector bundles over `𝕜 = ℝ` or `ℂ` whose fibres carry inner
products with continuous norms (`TauCeti.ContinuousFiberNorm`), over second-countable bases with
σ-finite measures `μ` and `ν`. Their external tensor product `V ⊠ W` over `M × N`, with the
tensor product fibre metric of `TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Hermitian`,
has the `L²` sections `L²(V ⊠ W, μ ⊗ ν)`. This file identifies them with the completed Hilbert
tensor product of the `L²` sections of the factors: there is a unitary

`L²(V, μ) ⊗̂ L²(W, ν) ≃ₗᵢ[𝕜] L²(V ⊠ W, μ ⊗ ν)`

(`TauCeti.LpSection.completedTensorProdEquiv`) sending `s ⊗ t` to the class of the pointwise
tensor `(x, y) ↦ s x ⊗ t y` (`TauCeti.LpSection.prodTmul`,
`TauCeti.LpSection.completedTensorProdEquiv_coe_tmul`).
Consequently, if `(uᵢ)` and `(vⱼ)` are Hilbert bases of `L²(V, μ)` and `L²(W, ν)`, for instance
smooth eigenbases of elliptic operators on two compact manifolds, then the pointwise tensors
`(x, y) ↦ uᵢ x ⊗ vⱼ y` form a Hilbert basis of `L²(V ⊠ W, μ ⊗ ν)`
(`HilbertBasis.externalTensor`): the product eigen-expansions are complete. This is the Hilbert
space on which the products `P ⊗ 1` and `1 ⊗ Q` of operators acting on the two factors act.

The proof reads sections in frames.

* The pure tensor `(x, y) ↦ s x ⊗ t y` of measurable sections is a measurable section of `V ⊠ W`
  (`TauCeti.AEStronglyMeasurableSection.externalTensor`): in the product of two trivializations,
  its coordinates are the pure tensors of the coordinates of `s` and `t`.
* If `Φ` and `Ψ` are measurable isometric frames of `V` and `W`
  (`TauCeti.IsMeasurableIsometricFrame`), their fibrewise tensor product `Φ x ⊗ Ψ y`
  (`TauCeti.ExternalTensor.tensorFrame`) is a measurable isometric frame of `V ⊠ W` for `μ ⊗ ν`
  (`TauCeti.IsMeasurableIsometricFrame.externalTensor`). The coordinates of a section `σ` in this
  frame are the inner products `⟪Φ x bᵢ ⊗ Ψ y cⱼ, σ (x, y)⟫` with the pure tensors of the frame
  vectors, for orthonormal bases `(bᵢ)` and `(cⱼ)` of the model fibres.
* The frames identify the three `L²` spaces with `L²` of vector-valued functions, where
  `L²(μ; V₀) ⊗̂ L²(ν; W₀) ≃ L²(μ ⊗ ν; V₀ ⊗ W₀)` is
  `MeasureTheory.Lp.completedTensorProdTmulEquiv`.

## Main declarations

* `TauCeti.LpSection.prodTmul`: the pointwise tensor `(x, y) ↦ s x ⊗ t y` as an element of
  `L²(V ⊠ W, μ ⊗ ν)`, with `TauCeti.LpSection.coeFn_prodTmul`, `TauCeti.LpSection.inner_prodTmul`
  and `TauCeti.LpSection.norm_prodTmul`. It is bilinear (`TauCeti.LpSection.prodTmul_add_left`,
  `TauCeti.LpSection.prodTmul_smul_left` and their right-hand versions).
* `TauCeti.LpSection.prodTmulL`: the pointwise tensor as a bounded bilinear map of norm at most
  `1`.
* `TauCeti.LpSection.completedTensorProdEquiv`: the unitary
  `L²(V, μ) ⊗̂ L²(W, ν) ≃ₗᵢ[𝕜] L²(V ⊠ W, μ ⊗ ν)`.
* `TauCeti.LpSection.completedTensorProdEquiv_coe_tmul`: its value `prodTmul s t` on `s ⊗ t`.
* `TauCeti.LpSection.completedTensorProdEquiv_symm_prodTmul`: its inverse on `prodTmul s t`.
* `TauCeti.LpSection.norm_sum_prodTmul`: the norm of a finite sum of pointwise tensors is that of
  the corresponding sum of tensors in `L²(V, μ) ⊗ L²(W, ν)`.
* `TauCeti.LpSection.eq_completedTensorProdEquiv_iff`: it is the only continuous linear map with
  these values on pure tensors.
* `HilbertBasis.externalTensor`: the product Hilbert basis of `L²(V ⊠ W, μ ⊗ ν)`, whose vectors
  are the pointwise tensors `prodTmul (b₁ i) (b₂ j)` (`HilbertBasis.externalTensor_apply`), the
  transport of `b₁ ⊗ b₂` along this unitary (`HilbertBasis.externalTensor_eq_mapₗᵢ`).

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (`L²(M × N) = L²(M) ⊗ L²(N)`).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators acting on sections of `E ⊠ F`).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter UniformSpace Module
open scoped TensorProduct InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {M N : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [SecondCountableTopology M] [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  [SecondCountableTopology N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace 𝕜 (W y)]
  [∀ y, FiniteDimensional 𝕜 (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle 𝕜 G W]
  {μ : Measure M} {ν : Measure N}

namespace TauCeti

/-- **Pure tensors of measurable sections are measurable.** If `s` is an a.e.-strongly measurable
section of `V` for `μ` and `t` one of `W` for `ν`, then `(x, y) ↦ s x ⊗ t y` is an a.e.-strongly
measurable section of `V ⊠ W` for `μ ⊗ ν`. -/
theorem AEStronglyMeasurableSection.externalTensor [SFinite μ] [SFinite ν] {s : ∀ x, V x}
    {t : ∀ y, W y} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (ht : AEStronglyMeasurableSection 𝕜 G ν t) :
    AEStronglyMeasurableSection 𝕜 (ProjectiveTensor 𝕜 F G) (μ.prod ν)
      (fun p ↦ (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p)) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact .of_isEmpty _
  rcases isEmpty_or_nonempty N with hN | hN
  · exact .of_isEmpty _
  obtain ⟨a, ha⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ F V (B := M)
  obtain ⟨b, hb⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ G W (B := N)
  -- Test measurability on the countably many products of the charts covering `M` and `N`.
  let e (n : ℕ × ℕ) :=
    (trivializationAt F V (a n.1)).externalTensor 𝕜 (trivializationAt G W (b n.2))
  have he : ⋃ n, (e n).baseSet = univ := eq_univ_of_forall fun p ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (ha.symm ▸ mem_univ p.1)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hb.symm ▸ mem_univ p.2)
    exact mem_iUnion.2 ⟨(i, j), by simpa [e] using And.intro hi hj⟩
  refine (aestronglyMeasurableSection_iff_of_iUnion_baseSet_eq_univ e he).2 fun n ↦ ?_
  set t₁ := trivializationAt F V (a n.1)
  set t₂ := trivializationAt G W (b n.2)
  have hU : MeasurableSet (t₁.baseSet ×ˢ t₂.baseSet) :=
    t₁.open_baseSet.measurableSet.prod t₂.open_baseSet.measurableSet
  simp only [e, Trivialization.baseSet_externalTensor]
  -- The coordinates are the pure tensors of the coordinates of `s` and `t`.
  have h₁ := (hs.aestronglyMeasurable_coord t₁).comp_fst (ν := ν.restrict t₂.baseSet)
  have h₂ := (ht.aestronglyMeasurable_coord t₂).comp_snd (μ := μ.restrict t₁.baseSet)
  rw [Measure.prod_restrict] at h₁ h₂
  refine ((ProjectiveTensor.tmulL 𝕜 F G).aestronglyMeasurable_comp₂ h₁ h₂).congr ?_
  filter_upwards [ae_restrict_mem hU] with p hp
  rw [Trivialization.externalTensor_apply_mk_tmul hp, ProjectiveTensor.tmulL_apply]

namespace LpSection

section ProdTmul

variable [ContinuousFiberNorm F V] [ContinuousFiberNorm G W] [SFinite μ] [SFinite ν]

/-- **The pointwise tensor of `L²` sections.** The class in `L²(V ⊠ W, μ ⊗ ν)` of the pointwise
tensor `(x, y) ↦ s x ⊗ t y` of `s ∈ L²(V, μ)` and `t ∈ L²(W, ν)`. -/
def prodTmul (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν) :=
  mk (fun p ↦ (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p))
    (s.aestronglyMeasurableSection.externalTensor t.aestronglyMeasurableSection)
    (by simpa only [ExternalTensor.norm_tmul] using s.memLp_norm.mul_prod t.memLp_norm)

/-- The representative of `TauCeti.LpSection.prodTmul s t` is the pointwise tensor of the
representatives of `s` and `t`. -/
theorem coeFn_prodTmul (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    ∀ᵐ p ∂μ.prod ν, prodTmul s t p = (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) :=
  coeFn_mk _ _

/-- **The tensor inner-product identity.** By Fubini's theorem, the inner product of two pointwise
tensors in `L²(V ⊠ W, μ ⊗ ν)` is the product of the inner products of their factors. -/
@[simp]
theorem inner_prodTmul (s₁ s₂ : LpSection 𝕜 F V 2 μ) (t₁ t₂ : LpSection 𝕜 G W 2 ν) :
    ⟪prodTmul s₁ t₁, prodTmul s₂ t₂⟫_𝕜 = ⟪s₁, s₂⟫_𝕜 * ⟪t₁, t₂⟫_𝕜 := by
  simp only [prodTmul, inner_mk, ExternalTensor.inner_tmul]
  exact integral_prod_mul (fun x ↦ ⟪s₁ x, s₂ x⟫_𝕜) fun y ↦ ⟪t₁ y, t₂ y⟫_𝕜

/-- The pointwise tensor of `L²` sections is norm-multiplicative. -/
@[simp]
theorem norm_prodTmul (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    ‖prodTmul s t‖ = ‖s‖ * ‖t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  exact_mod_cast (by simpa only [inner_self_eq_norm_sq_to_K] using inner_prodTmul s s t t :
    ((‖prodTmul s t‖ : ℝ) : 𝕜) ^ 2 = ((‖s‖ : ℝ) : 𝕜) ^ 2 * ((‖t‖ : ℝ) : 𝕜) ^ 2)

/-- The pointwise tensor of `L²` sections is additive in its first argument. -/
theorem prodTmul_add_left (s₁ s₂ : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmul (s₁ + s₂) t = prodTmul s₁ t + prodTmul s₂ t := by
  ext1
  filter_upwards [coeFn_prodTmul (s₁ + s₂) t, coeFn_prodTmul s₁ t, coeFn_prodTmul s₂ t,
    coeFn_add (prodTmul s₁ t) (prodTmul s₂ t),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_add s₁ s₂)] with p h h₁ h₂ hadd hs
  rw [h, hadd, h₁, h₂, hs]
  exact TensorProduct.add_tmul _ _ _

/-- The pointwise tensor of `L²` sections is additive in its second argument. -/
theorem prodTmul_add_right (s : LpSection 𝕜 F V 2 μ) (t₁ t₂ : LpSection 𝕜 G W 2 ν) :
    prodTmul s (t₁ + t₂) = prodTmul s t₁ + prodTmul s t₂ := by
  ext1
  filter_upwards [coeFn_prodTmul s (t₁ + t₂), coeFn_prodTmul s t₁, coeFn_prodTmul s t₂,
    coeFn_add (prodTmul s t₁) (prodTmul s t₂),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_add t₁ t₂)] with p h h₁ h₂ hadd ht
  rw [h, hadd, h₁, h₂, ht]
  exact TensorProduct.tmul_add _ _ _

/-- The pointwise tensor of `L²` sections is homogeneous in its first argument. -/
theorem prodTmul_smul_left (c : 𝕜) (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmul (c • s) t = c • prodTmul s t := by
  ext1
  filter_upwards [coeFn_prodTmul (c • s) t, coeFn_prodTmul s t, coeFn_smul (prodTmul s t) c,
    Measure.quasiMeasurePreserving_fst.ae (coeFn_smul s c)] with p h h₁ hsmul hs
  rw [h, hsmul, h₁, hs]
  simpa only [one_smul, mul_one] using ExternalTensor.smul_tmul_smul c 1 (s p.1) (t p.2)

/-- The pointwise tensor of `L²` sections is homogeneous in its second argument. -/
theorem prodTmul_smul_right (c : 𝕜) (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmul s (c • t) = c • prodTmul s t := by
  ext1
  filter_upwards [coeFn_prodTmul s (c • t), coeFn_prodTmul s t, coeFn_smul (prodTmul s t) c,
    Measure.quasiMeasurePreserving_snd.ae (coeFn_smul t c)] with p h h₁ hsmul ht
  rw [h, hsmul, h₁, ht]
  simpa only [one_smul, one_mul] using ExternalTensor.smul_tmul_smul 1 c (s p.1) (t p.2)

/-- The pointwise tensor of `L²` sections vanishes when its first argument does. -/
@[simp]
theorem prodTmul_zero_left (t : LpSection 𝕜 G W 2 ν) :
    prodTmul (0 : LpSection 𝕜 F V 2 μ) t = 0 := by
  rw [← zero_smul 𝕜 (0 : LpSection 𝕜 F V 2 μ), prodTmul_smul_left, zero_smul]

/-- The pointwise tensor of `L²` sections vanishes when its second argument does. -/
@[simp]
theorem prodTmul_zero_right (s : LpSection 𝕜 F V 2 μ) :
    prodTmul s (0 : LpSection 𝕜 G W 2 ν) = 0 := by
  rw [← zero_smul 𝕜 (0 : LpSection 𝕜 G W 2 ν), prodTmul_smul_right, zero_smul]

/-- The pointwise tensor of `L²` sections commutes with negation in its first argument. -/
@[simp]
theorem prodTmul_neg_left (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmul (-s) t = -prodTmul s t := by
  rw [← neg_one_smul 𝕜 s, prodTmul_smul_left, neg_one_smul]

/-- The pointwise tensor of `L²` sections commutes with negation in its second argument. -/
@[simp]
theorem prodTmul_neg_right (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmul s (-t) = -prodTmul s t := by
  rw [← neg_one_smul 𝕜 t, prodTmul_smul_right, neg_one_smul]

/-- **The pointwise tensor of `L²` sections as a bounded bilinear map.**
`prodTmulL s t = prodTmul s t`, packaged so that either factor can be fixed. Its operator norm is
at most `1`. -/
def prodTmulL : LpSection 𝕜 F V 2 μ →L[𝕜] LpSection 𝕜 G W 2 ν →L[𝕜]
    LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 prodTmul prodTmul_add_left prodTmul_smul_left prodTmul_add_right
      prodTmul_smul_right)
    1 fun s t ↦ by simp

/-- Applying the bilinear map `TauCeti.LpSection.prodTmulL` gives the pointwise tensor. -/
@[simp]
theorem prodTmulL_apply (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    prodTmulL s t = prodTmul s t :=
  LinearMap.mkContinuous₂_apply _ _ _ _

/-- The bilinear map `TauCeti.LpSection.prodTmulL` has operator norm at most one. -/
theorem norm_prodTmulL_le :
    ‖(prodTmulL : LpSection 𝕜 F V 2 μ →L[𝕜] LpSection 𝕜 G W 2 ν →L[𝕜] _)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end ProdTmul

end LpSection

section Frame

variable {V₀ W₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀]
  [FiniteDimensional 𝕜 V₀] [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [FiniteDimensional 𝕜 W₀]
  [ContinuousFiberNorm F V] [ContinuousFiberNorm G W]

/-- **Tensor products of measurable isometric frames.** If `Φ` is a measurable isometric frame of
`V` for `μ` and `Ψ` one of `W` for `ν`, then `(x, y) ↦ Φ x ⊗ Ψ y` is a measurable isometric frame
of `V ⊠ W` for `μ ⊗ ν`. -/
theorem IsMeasurableIsometricFrame.externalTensor [SFinite μ] [SFinite ν]
    {Φ : ∀ x, V₀ ≃ₗᵢ[𝕜] V x} {Ψ : ∀ y, W₀ ≃ₗᵢ[𝕜] W y} (hΦ : IsMeasurableIsometricFrame F μ Φ)
    (hΨ : IsMeasurableIsometricFrame G ν Ψ) :
    IsMeasurableIsometricFrame (ProjectiveTensor 𝕜 F G) (μ.prod ν)
      (ExternalTensor.tensorFrame Φ Ψ) := by
  let b := (stdOrthonormalBasis 𝕜 V₀).tensorProduct (stdOrthonormalBasis 𝕜 W₀)
  -- The frame vectors `Φ x bᵢ ⊗ Ψ y cⱼ` are measurable sections.
  have hu (k) : AEStronglyMeasurableSection 𝕜 (ProjectiveTensor 𝕜 F G) (μ.prod ν)
      (fun p ↦ ExternalTensor.tensorFrame Φ Ψ p (b k)) := by
    simpa only [b, OrthonormalBasis.tensorProduct_apply', ExternalTensor.tensorFrame_tmul] using
      (hΦ.aestronglyMeasurableSection_apply aestronglyMeasurable_const).externalTensor
        (hΨ.aestronglyMeasurableSection_apply aestronglyMeasurable_const)
  refine isMeasurableIsometricFrame_iff.2 fun σ ↦ ⟨fun hσ ↦ ?_, fun hf ↦ ?_⟩
  · -- The coordinates of `σ` are its inner products with the frame vectors.
    refine (Finset.univ.aestronglyMeasurable_fun_sum fun k _ ↦
      ((hu k).aestronglyMeasurable_inner hσ).smul_const (b k)).congr (.of_forall fun p ↦ ?_)
    exact ((ExternalTensor.tensorFrame Φ Ψ p).symm_apply_eq_sum_inner b (σ p)).symm
  · -- Conversely, `σ` is the combination of the frame vectors with its coordinates.
    refine (AEStronglyMeasurableSection.sum Finset.univ fun k _ ↦
      AEStronglyMeasurableSection.smul
        ((aestronglyMeasurable_const (b := b k)).inner hf) (hu k)).congr
        (.of_forall fun p ↦ ?_)
    conv_rhs => rw [← (ExternalTensor.tensorFrame Φ Ψ p).apply_symm_apply (σ p),
      ← b.sum_repr' ((ExternalTensor.tensorFrame Φ Ψ p).symm (σ p))]
    simp only [map_sum, map_smul]

end Frame

section Unitary

variable [ContinuousFiberNorm F V] [ContinuousFiberNorm G W] [SigmaFinite μ] [SigmaFinite ν]

namespace LpSection

variable (𝕜 F V) in
/-- The measurable isometric frame of `V` modelled on `𝕜ʳ` used to read `L²(V, μ)`. -/
private def frame (x : M) :
    EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) ≃ₗᵢ[𝕜] V x :=
  (exists_isMeasurableIsometricFrame F V (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)))
    finrank_euclideanSpace_fin).choose x

omit [∀ x, FiniteDimensional 𝕜 (V x)] in
private theorem isMeasurableIsometricFrame_frame (μ : Measure M) :
    IsMeasurableIsometricFrame F μ (frame 𝕜 F V) :=
  (exists_isMeasurableIsometricFrame F V (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)))
    finrank_euclideanSpace_fin).choose_spec μ

/-- **`L²` of an external tensor product is the completed Hilbert tensor product.** For finite-rank
bundles `V` and `W` with continuous fibre metrics over second-countable bases, and σ-finite
measures `μ` and `ν`, the unitary from the completion of `L²(V, μ) ⊗[𝕜] L²(W, ν)` onto
`L²(V ⊠ W, μ ⊗ ν)` sending `s ⊗ t` to the class of the pointwise tensor `(x, y) ↦ s x ⊗ t y`
(`TauCeti.LpSection.completedTensorProdEquiv_coe_tmul`). -/
def completedTensorProdEquiv :
    Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) ≃ₗᵢ[𝕜]
      LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν) :=
  have hΦ := isMeasurableIsometricFrame_frame (𝕜 := 𝕜) (F := F) (V := V) μ
  have hΨ := isMeasurableIsometricFrame_frame (𝕜 := 𝕜) (F := G) (V := W) ν
  let A : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν ≃ₗᵢ[𝕜]
      Lp (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) 2 μ ⊗[𝕜]
        Lp (EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) 2 ν :=
    TensorProduct.congrIsometry (hΦ.lpSectionEquiv 2) (hΨ.lpSectionEquiv 2)
  let B : LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν) ≃ₗᵢ[𝕜]
      Lp (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) ⊗[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 G))) 2
        (μ.prod ν) :=
    (hΦ.externalTensor hΨ).lpSectionEquiv 2
  A.completion.trans (Lp.completedTensorProdTmulEquiv.trans B.symm)

/-- `TauCeti.LpSection.completedTensorProdEquiv` sends `s ⊗ t` to the class of the pointwise tensor
`(x, y) ↦ s x ⊗ t y`. -/
@[simp]
theorem completedTensorProdEquiv_coe_tmul (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν) :
    completedTensorProdEquiv
      ((s ⊗ₜ[𝕜] t : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) :
        Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)) = prodTmul s t := by
  have hΦ := isMeasurableIsometricFrame_frame (𝕜 := 𝕜) (F := F) (V := V) μ
  have hΨ := isMeasurableIsometricFrame_frame (𝕜 := 𝕜) (F := G) (V := W) ν
  simp only [completedTensorProdEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.completion_apply_coe, TensorProduct.congrIsometry_apply,
    TensorProduct.congr_tmul, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  ext1
  filter_upwards [(hΦ.externalTensor hΨ).coeFn_lpSectionEquiv_symm 2 _,
    Lp.coeFn_completedTensorProdTmulEquiv_coe_tmul (𝕜 := 𝕜) (hΦ.lpSectionEquiv 2 s)
      (hΨ.lpSectionEquiv 2 t),
    Measure.quasiMeasurePreserving_fst.ae (hΦ.coeFn_lpSectionEquiv 2 s),
    Measure.quasiMeasurePreserving_snd.ae (hΨ.coeFn_lpSectionEquiv 2 t),
    coeFn_prodTmul s t] with p h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, ExternalTensor.tensorFrame_tmul, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The representative of `TauCeti.LpSection.completedTensorProdEquiv (s ⊗ t)` is the pointwise
tensor `(x, y) ↦ s x ⊗ t y`. -/
theorem coeFn_completedTensorProdEquiv_coe_tmul (s : LpSection 𝕜 F V 2 μ)
    (t : LpSection 𝕜 G W 2 ν) :
    ∀ᵐ p ∂μ.prod ν, completedTensorProdEquiv
      ((s ⊗ₜ[𝕜] t : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) :
        Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)) p =
      (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) := by
  rw [completedTensorProdEquiv_coe_tmul]
  exact coeFn_prodTmul s t

/-- The inverse of `TauCeti.LpSection.completedTensorProdEquiv` sends the pointwise tensor
`TauCeti.LpSection.prodTmul s t` back to `s ⊗ t`. -/
@[simp]
theorem completedTensorProdEquiv_symm_prodTmul (s : LpSection 𝕜 F V 2 μ)
    (t : LpSection 𝕜 G W 2 ν) :
    completedTensorProdEquiv.symm (prodTmul s t) =
      ((s ⊗ₜ[𝕜] t : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) :
        Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedTensorProdEquiv_coe_tmul]

/-- The inverse of `TauCeti.LpSection.completedTensorProdEquiv` sends the class of the pointwise
tensor `(x, y) ↦ s x ⊗ t y` back to `s ⊗ t`. -/
theorem completedTensorProdEquiv_symm_eq_coe_tmul
    {σ : LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν)}
    (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν)
    (h : ∀ᵐ p ∂μ.prod ν, σ p = (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p)) :
    completedTensorProdEquiv.symm σ =
      ((s ⊗ₜ[𝕜] t : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) :
        Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)) := by
  rw [← completedTensorProdEquiv_symm_prodTmul]
  congr 1
  ext1
  filter_upwards [h, coeFn_prodTmul s t] with p h₁ h₂
  rw [h₁, h₂]

/-- **The norm of a sum of pointwise tensors.** The norm in `L²(V ⊠ W, μ ⊗ ν)` of a finite sum
`∑ₐ sₐ ⊠ tₐ` of pointwise tensors of `L²` sections is the norm of `∑ₐ sₐ ⊗ tₐ` in the inner
product space `L²(V, μ) ⊗ L²(W, ν)`. -/
theorem norm_sum_prodTmul {α : Type*} (u : Finset α) (s : α → LpSection 𝕜 F V 2 μ)
    (t : α → LpSection 𝕜 G W 2 ν) :
    ‖∑ a ∈ u, prodTmul (s a) (t a)‖ =
      ‖(∑ a ∈ u, s a ⊗ₜ[𝕜] t a : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)‖ := by
  rw [eq_comm, ← Completion.norm_coe, ← completedTensorProdEquiv.norm_map,
    ← Completion.coe_toComplₗᵢ (𝕜 := 𝕜), map_sum, map_sum]
  simp

/-- **Uniqueness.** `TauCeti.LpSection.completedTensorProdEquiv` is the only continuous linear map
from the completed tensor product to `L²(V ⊠ W, μ ⊗ ν)` sending each `s ⊗ t` to the class of the
pointwise tensor `(x, y) ↦ s x ⊗ t y`. -/
theorem eq_completedTensorProdEquiv_iff
    {T : Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) →L[𝕜]
      LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν)} :
    T = completedTensorProdEquiv.toContinuousLinearEquiv.toContinuousLinearMap ↔
      ∀ (s : LpSection 𝕜 F V 2 μ) (t : LpSection 𝕜 G W 2 ν),
        ∀ᵐ p ∂μ.prod ν, T ((s ⊗ₜ[𝕜] t : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν) :
          Completion (LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν)) p =
          (s p.1 ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) := by
  refine ⟨fun h s t ↦ h ▸ coeFn_completedTensorProdEquiv_coe_tmul s t, fun h ↦ ?_⟩
  -- Both maps extend the same map from the algebraic tensor product to its completion.
  let f := completedTensorProdEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Completion.toComplL : LpSection 𝕜 F V 2 μ ⊗[𝕜] LpSection 𝕜 G W 2 ν →L[𝕜] _)
  refine (ContinuousLinearMap.fromCompletion_unique f T fun x ↦ ?_).symm.trans
    (ContinuousLinearMap.fromCompletion_unique f _ fun x ↦ rfl)
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, Completion.coe_add, map_add, h₁, h₂]
  | tmul s t =>
    ext1
    filter_upwards [h s t, coeFn_prodTmul s t] with p h₁ h₂
    simp [f, h₁, h₂]

end LpSection

end Unitary

end TauCeti

namespace HilbertBasis

open TauCeti

variable [ContinuousFiberNorm F V] [ContinuousFiberNorm G W] [SigmaFinite μ] [SigmaFinite ν]
  {ι₁ ι₂ : Type*}

/-- **The product Hilbert basis.** The pointwise tensors `(x, y) ↦ b₁ i x ⊗ b₂ j y` of Hilbert
bases of `L²(V, μ)` and `L²(W, ν)` form a Hilbert basis of `L²(V ⊠ W, μ ⊗ ν)`, indexed by the
product of the index types. -/
def externalTensor (b₁ : HilbertBasis ι₁ 𝕜 (LpSection 𝕜 F V 2 μ))
    (b₂ : HilbertBasis ι₂ 𝕜 (LpSection 𝕜 G W 2 ν)) :
    HilbertBasis (ι₁ × ι₂) 𝕜
      (LpSection 𝕜 (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) 2 (μ.prod ν)) :=
  (b₁.tensorProduct b₂).mapₗᵢ (LpSection.completedTensorProdEquiv)

/-- The product Hilbert basis is the Hilbert basis `b₁ ⊗ b₂` of the completed tensor product,
transported along the unitary `TauCeti.LpSection.completedTensorProdEquiv`. -/
theorem externalTensor_eq_mapₗᵢ (b₁ : HilbertBasis ι₁ 𝕜 (LpSection 𝕜 F V 2 μ))
    (b₂ : HilbertBasis ι₂ 𝕜 (LpSection 𝕜 G W 2 ν)) :
    b₁.externalTensor b₂ = (b₁.tensorProduct b₂).mapₗᵢ LpSection.completedTensorProdEquiv :=
  (rfl)

/-- The vector of `HilbertBasis.externalTensor` at `(i, j)` is the pointwise tensor of the
corresponding factor vectors. -/
@[simp]
theorem externalTensor_apply (b₁ : HilbertBasis ι₁ 𝕜 (LpSection 𝕜 F V 2 μ))
    (b₂ : HilbertBasis ι₂ 𝕜 (LpSection 𝕜 G W 2 ν)) (ij : ι₁ × ι₂) :
    b₁.externalTensor b₂ ij = LpSection.prodTmul (b₁ ij.1) (b₂ ij.2) := by
  rw [externalTensor, mapₗᵢ_apply, tensorProduct_apply',
    LpSection.completedTensorProdEquiv_coe_tmul]

/-- The representative of the vector of `HilbertBasis.externalTensor` at `(i, j)` is the pointwise
tensor of the representatives of the corresponding factor vectors. -/
theorem coeFn_externalTensor_apply (b₁ : HilbertBasis ι₁ 𝕜 (LpSection 𝕜 F V 2 μ))
    (b₂ : HilbertBasis ι₂ 𝕜 (LpSection 𝕜 G W 2 ν)) (ij : ι₁ × ι₂) :
    ∀ᵐ p ∂μ.prod ν, b₁.externalTensor b₂ ij p = (b₁ ij.1 p.1 ⊗ₜ[𝕜] b₂ ij.2 p.2 :
      ExternalTensor 𝕜 V W p) := by
  rw [externalTensor_apply]
  exact LpSection.coeFn_prodTmul _ _

end HilbertBasis
