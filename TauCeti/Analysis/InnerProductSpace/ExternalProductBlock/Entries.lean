/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic

/-!
# External product blocks with independent entries

The external product block `ContinuousLinearMap.externalProductBlock A B` is the operator

`[[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : (V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁) → (V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)`,

whose two diagonal entries, and whose two off-diagonal entries, are tied by adjunction. When the
block is assembled from approximations of two operators `P`, `Q` and of their adjoints `P*`, `Q*`,
these ties are lost: for instance the full symbol of the formal adjoint of a pseudodifferential
operator is not the pointwise adjoint of its full symbol. This file defines the block

`[[A ⊗ 1, -(1 ⊗ B')], [1 ⊗ B, A' ⊗ 1]]`

with four independent entries (`ContinuousLinearMap.externalProductBlockOfEntries`). It is linear
and continuous in the four entries jointly (`ContinuousLinearMap.externalProductBlockOfEntriesL`),
and for `A' = A†` and `B' = B†` it is the external product block
(`ContinuousLinearMap.externalProductBlockOfEntries_adjoint_adjoint`).

## Main declarations

* `ContinuousLinearMap.externalProductBlockOfEntries`: the block with four independent entries.
* `ContinuousLinearMap.norm_externalProductBlockOfEntries_le`: it is bounded by twice the sum of
  the norms of its entries.
* `ContinuousLinearMap.externalProductBlockOfEntriesL`: the block as a continuous linear map of
  the four entries.
* `ContinuousLinearMap.externalProductBlockOfEntries_adjoint_adjoint`: the external product block
  is the case of adjoint entries.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9 (the product of two elliptic
  operators).
-/

public section

noncomputable section

open scoped TensorProduct

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [NormedAddCommGroup V₁]
  [InnerProductSpace 𝕜 V₁] [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]

/-- The block operator with four independent entries `A : V₀ → V₁`, `A' : V₁ → V₀`,
`B : W₀ → W₁` and `B' : W₁ → W₀`,

`[[A ⊗ 1, -(1 ⊗ B')], [1 ⊗ B, A' ⊗ 1]] : (V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁) → (V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)`

on the Hilbert sums. For `A' = A†` and `B' = B†` it is `externalProductBlock A B`
(`ContinuousLinearMap.externalProductBlockOfEntries_adjoint_adjoint`). -/
def externalProductBlockOfEntries (A : V₀ →L[𝕜] V₁) (A' : V₁ →L[𝕜] V₀) (B : W₀ →L[𝕜] W₁)
    (B' : W₁ →L[𝕜] W₀) :
    WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) →L[𝕜] WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁)) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap ∘L
    ((A.rTensor W₀ ∘L fst 𝕜 _ _ - B'.lTensor V₁ ∘L snd 𝕜 _ _).prod
      (B.lTensor V₀ ∘L fst 𝕜 _ _ + A'.rTensor W₁ ∘L snd 𝕜 _ _)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap

variable (A : V₀ →L[𝕜] V₁) (A' : V₁ →L[𝕜] V₀) (B : W₀ →L[𝕜] W₁) (B' : W₁ →L[𝕜] W₀)

theorem externalProductBlockOfEntries_apply (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    externalProductBlockOfEntries A A' B B' w = WithLp.toLp 2
      (A.rTensor W₀ w.fst - B'.lTensor V₁ w.snd, B.lTensor V₀ w.fst + A'.rTensor W₁ w.snd) :=
  (rfl)

@[simp]
theorem fst_externalProductBlockOfEntries (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlockOfEntries A A' B B' w).fst =
      A.rTensor W₀ w.fst - B'.lTensor V₁ w.snd :=
  (rfl)

@[simp]
theorem snd_externalProductBlockOfEntries (w : WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁))) :
    (externalProductBlockOfEntries A A' B B' w).snd =
      B.lTensor V₀ w.fst + A'.rTensor W₁ w.snd :=
  (rfl)

/-- **The external product block is the block of adjoint entries.** -/
@[simp]
theorem externalProductBlockOfEntries_adjoint_adjoint [CompleteSpace V₀] [CompleteSpace V₁]
    [CompleteSpace W₀] [CompleteSpace W₁] :
    externalProductBlockOfEntries A A.adjoint B B.adjoint = externalProductBlock A B := by
  ext w : 1
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

@[simp]
theorem externalProductBlockOfEntries_zero :
    externalProductBlockOfEntries (0 : V₀ →L[𝕜] V₁) (0 : V₁ →L[𝕜] V₀) (0 : W₀ →L[𝕜] W₁)
      (0 : W₁ →L[𝕜] W₀) = 0 := by
  ext w : 1
  exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- The block with independent entries is additive in the four entries. -/
theorem externalProductBlockOfEntries_add (A₂ : V₀ →L[𝕜] V₁) (A₂' : V₁ →L[𝕜] V₀)
    (B₂ : W₀ →L[𝕜] W₁) (B₂' : W₁ →L[𝕜] W₀) :
    externalProductBlockOfEntries (A + A₂) (A' + A₂') (B + B₂) (B' + B₂') =
      externalProductBlockOfEntries A A' B B' + externalProductBlockOfEntries A₂ A₂' B₂ B₂' := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, fst_externalProductBlockOfEntries, rTensor_add, lTensor_add,
      add_apply, WithLp.add_fst]
    abel
  · simp only [WithLp.ofLp_snd, snd_externalProductBlockOfEntries, rTensor_add, lTensor_add,
      add_apply, WithLp.add_snd]
    abel

/-- The block with independent entries is homogeneous in the four entries. -/
theorem externalProductBlockOfEntries_smul (c : 𝕜) :
    externalProductBlockOfEntries (c • A) (c • A') (c • B) (c • B') =
      c • externalProductBlockOfEntries A A' B B' := by
  ext w : 1
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [smul_sub]
  · simp [smul_add]

/-- The block with independent entries is bounded by twice the sum of the norms of its
entries. -/
theorem norm_externalProductBlockOfEntries_le :
    ‖externalProductBlockOfEntries A A' B B'‖ ≤ 2 * (‖A‖ + ‖A'‖ + ‖B‖ + ‖B'‖) := by
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h₁ := WithLp.norm_fst_le (x := w)
  have h₂ := WithLp.norm_snd_le (x := w)
  have hA : ‖A.rTensor W₀ w.fst‖ ≤ ‖A‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₁).trans (by gcongr; exact norm_rTensor_le _ _)
  have hA' : ‖A'.rTensor W₁ w.snd‖ ≤ ‖A'‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₂).trans (by gcongr; exact norm_rTensor_le _ _)
  have hB : ‖B.lTensor V₀ w.fst‖ ≤ ‖B‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₁).trans (by gcongr; exact norm_lTensor_le _ _)
  have hB' : ‖B'.lTensor V₁ w.snd‖ ≤ ‖B'‖ * ‖w‖ :=
    (le_opNorm_of_le _ h₂).trans (by gcongr; exact norm_lTensor_le _ _)
  set S := ‖A‖ + ‖A'‖ + ‖B‖ + ‖B'‖
  have hX : ‖(externalProductBlockOfEntries A A' B B' w).fst‖ ≤ S * ‖w‖ := by
    rw [fst_externalProductBlockOfEntries]
    nlinarith [norm_sub_le (A.rTensor W₀ w.fst) (B'.lTensor V₁ w.snd), norm_nonneg A',
      norm_nonneg B, norm_nonneg w]
  have hY : ‖(externalProductBlockOfEntries A A' B B' w).snd‖ ≤ S * ‖w‖ := by
    rw [snd_externalProductBlockOfEntries]
    nlinarith [norm_add_le (B.lTensor V₀ w.fst) (A'.rTensor W₁ w.snd), norm_nonneg A,
      norm_nonneg B', norm_nonneg w]
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (externalProductBlockOfEntries A A' B B' w)
  have hc : 0 ≤ S * ‖w‖ := by positivity
  nlinarith [norm_nonneg (externalProductBlockOfEntries A A' B B' w),
    norm_nonneg (externalProductBlockOfEntries A A' B B' w).fst,
    norm_nonneg (externalProductBlockOfEntries A A' B B' w).snd]

variable (𝕜 V₀ V₁ W₀ W₁) in
/-- The block with independent entries, `[[A ⊗ 1, -(1 ⊗ B')], [1 ⊗ B, A' ⊗ 1]]`, as a continuous
linear map of the four entries `((A, A'), (B, B'))`. -/
def externalProductBlockOfEntriesL :
    ((V₀ →L[𝕜] V₁) × (V₁ →L[𝕜] V₀)) × ((W₀ →L[𝕜] W₁) × (W₁ →L[𝕜] W₀)) →L[𝕜]
      WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) →L[𝕜] WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁)) :=
  LinearMap.mkContinuous
    { toFun T := externalProductBlockOfEntries T.1.1 T.1.2 T.2.1 T.2.2
      map_add' _ _ := externalProductBlockOfEntries_add _ _ _ _ _ _ _ _
      map_smul' _ _ := externalProductBlockOfEntries_smul _ _ _ _ _ }
    8 fun T ↦ (norm_externalProductBlockOfEntries_le _ _ _ _).trans (by
      have h₁ := (norm_fst_le T.1).trans (norm_fst_le T)
      have h₂ := (norm_snd_le T.1).trans (norm_fst_le T)
      have h₃ := (norm_fst_le T.2).trans (norm_snd_le T)
      have h₄ := (norm_snd_le T.2).trans (norm_snd_le T)
      linarith)

@[simp]
theorem externalProductBlockOfEntriesL_apply
    (T : ((V₀ →L[𝕜] V₁) × (V₁ →L[𝕜] V₀)) × ((W₀ →L[𝕜] W₁) × (W₁ →L[𝕜] W₀))) :
    externalProductBlockOfEntriesL 𝕜 V₀ V₁ W₀ W₁ T =
      externalProductBlockOfEntries T.1.1 T.1.2 T.2.1 T.2.2 :=
  (rfl)

end ContinuousLinearMap
