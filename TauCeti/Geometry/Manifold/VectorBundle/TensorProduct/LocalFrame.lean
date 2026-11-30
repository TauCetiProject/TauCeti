/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.BigOperators

/-!
# Local frames of a tensor product trivialization

Let `e₁`, `e₂` be trivializations of finite-rank vector bundles `E₁`, `E₂` with local frames
`(eᵢ)`, `(fⱼ)` for bases `b₁`, `b₂` of the model fibres. Over the intersection of their base sets,
the local frame of the tensor product trivialization for the tensor product basis consists of the
pure tensors `eᵢ ⊗ fⱼ` (`Bundle.Trivialization.localFrame_tensorProduct`), and the coefficient of a
pure tensor `v ⊗ w` on `eᵢ ⊗ fⱼ` is the product of the coefficient of `v` on `eᵢ` and that of `w`
on `fⱼ` (`Bundle.Trivialization.localFrameCoeff_tensorProduct_tmul`).
-/

public section

open Bundle FiberBundle Module
open scoped Manifold TensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] [ContMDiffVectorBundle 1 F₁ E₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂] [ContMDiffVectorBundle 1 F₂ E₂ I]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

namespace Bundle.Trivialization

variable {e₁ : Trivialization F₁ (π F₁ E₁)} [MemTrivializationAtlas e₁]
  {e₂ : Trivialization F₂ (π F₂ E₂)} [MemTrivializationAtlas e₂]
  {ι κ : Type*} (b₁ : Basis ι 𝕜 F₁) (b₂ : Basis κ 𝕜 F₂) {x : M}

/-- Over the common base set, the local frame of the tensor product of two trivializations, for
the tensor product of two bases, consists of the pure tensors of their local frames. -/
theorem localFrame_tensorProduct (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (i : ι) (j : κ) :
    (e₁.tensorProduct 𝕜 e₂).localFrame (TauCeti.ProjectiveTensor.basis b₁ b₂) (i, j) x =
      e₁.localFrame b₁ i x ⊗ₜ[𝕜] e₂.localFrame b₂ j x := by
  have hx' : x ∈ (e₁.tensorProduct 𝕜 e₂).baseSet := by rwa [baseSet_tensorProduct]
  rw [localFrame_apply_of_mem_baseSet _ _ hx', localFrame_apply_of_mem_baseSet _ _ hx.1,
    localFrame_apply_of_mem_baseSet _ _ hx.2]
  simp only [basisAt, Basis.map_apply, linearEquivAt_symm_apply,
    TauCeti.ProjectiveTensor.basis_apply]
  exact tensorProduct_symm_apply_tmul hx _ _

/-- Over the common base set, the coefficient of a pure tensor `v ⊗ w` on the frame vector
`eᵢ ⊗ fⱼ` of the tensor product trivialization is the product of the coefficient of `v` on `eᵢ`
and that of `w` on `fⱼ`. -/
theorem localFrameCoeff_tensorProduct_tmul [Finite ι] [Finite κ]
    (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (i : ι) (j : κ) (v : E₁ x) (w : E₂ x) :
    (e₁.tensorProduct 𝕜 e₂).localFrameCoeff I (TauCeti.ProjectiveTensor.basis b₁ b₂) (i, j) x
        (v ⊗ₜ[𝕜] w) =
      e₁.localFrameCoeff I b₁ i x v * e₂.localFrameCoeff I b₂ j x w := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hx' : x ∈ (e₁.tensorProduct 𝕜 e₂).baseSet := by rwa [baseSet_tensorProduct]
  -- Expand `v` and `w` in the frames; `v ⊗ w` is then a combination of the frame `eᵢ ⊗ fⱼ`.
  have hv := e₁.eq_sum_localFrameCoeff_smul (I := I) (b := b₁) (s := extend F₁ v) hx.1
  have hw := e₂.eq_sum_localFrameCoeff_smul (I := I) (b := b₂) (s := extend F₂ w) hx.2
  simp only [extend_apply_self] at hv hw
  conv_lhs => rw [hv, hw]
  simp only [TensorProduct.sum_smul_tmul_sum_smul, ← localFrame_tensorProduct b₁ b₂ hx, map_sum,
    map_smul, TauCeti.Manifold.localFrameCoeff_localFrame _ hx', Prod.mk.injEq, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_and]
  simp

end Bundle.Trivialization
