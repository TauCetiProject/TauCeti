/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Completion
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod

/-!
# The external product block is the even-to-odd part of the graded tensor sum

Let `A : V₀ →L[𝕜] V₁` and `B : W₀ →L[𝕜] W₁` be bounded operators between Hilbert spaces, with
Hermitian dilations `D_A = [[0, A†], [A, 0]]` on `V₀ ⊕ V₁` and `D_B = [[0, B†], [B, 0]]` on
`W₀ ⊕ W₁` (`ContinuousLinearMap.hermitianDilation`), and grade `V₀ ⊕ V₁` by `Γ = 1 ⊕ -1`. Atiyah
and Singer form the product of `A` and `B` as the graded tensor sum

`D = D_A ⊗ 1 + Γ ⊗ D_B`

on the completed tensor product `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)`. Split this space into its even part
`(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)` and its odd part `(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` for the total grading
`Γ ⊗ Γ'`, `Γ' = 1 ⊕ -1` (`TensorProduct.evenOddIsometryCompletion`). This file shows that the
splitting carries `D` to the Hermitian dilation of the external product block

`K = [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]] : (V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁) → (V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)`

(`ContinuousLinearMap.externalProductBlockCompletion`), that is, `D` becomes `[[0, K†], [K, 0]]`
(`ContinuousLinearMap.evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add`). So `D` is
odd for `Γ ⊗ Γ'`, and its even-to-odd part is `K`: `D` maps an even vector `w` to the odd vector
whose components are `K` applied to those of `w`
(`evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add_of_eq_self`, in the
`ContinuousLinearMap` namespace).
This is the identification of the even-to-odd block of `D` with the displayed matrix of Atiyah and
Singer, whose index is `index A · index B`
(`ContinuousLinearMap.index_externalProductBlockCompletion`).

On a pure tensor `(x₀, x₁) ⊗ (y₀, y₁)` both sides send the even components `(x₀ ⊗ y₀, x₁ ⊗ y₁)` to
`(A x₀ ⊗ y₀ - x₁ ⊗ B† y₁, x₀ ⊗ B y₀ + A† x₁ ⊗ y₁)`, and the odd components `(x₁ ⊗ y₀, x₀ ⊗ y₁)` to
`(A† x₁ ⊗ y₀ + x₀ ⊗ B† y₁, A x₀ ⊗ y₁ - x₁ ⊗ B y₀)`, the latter being `K† = K(A†, -B)`
(`ContinuousLinearMap.adjoint_externalProductBlockCompletion`).

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §2, p. 490 (the external product of symbol complexes) and §9, pp. 526–530 (the product of two
  elliptic operators).
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]

/-- **The graded tensor sum of two Hermitian dilations is the Hermitian dilation of the external
product block.** Splitting `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` into its even and odd parts carries
`D_A ⊗ 1 + Γ ⊗ D_B`, for `Γ = 1 ⊕ -1`, to `[[0, K†], [K, 0]]`, where `K` is the external product
block of `A` and `B`. -/
theorem evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add (A : V₀ →L[𝕜] V₁)
    (B : W₀ →L[𝕜] W₁) (w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) w +
          mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation w) =
      (externalProductBlockCompletion A B).hermitianDilation
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w) := by
  have h := completion_ext
    (l := ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv : _ →L[𝕜] _) ∘L
      (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) +
        mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
          (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation))
    (l' := (externalProductBlockCompletion A B).hermitianDilation ∘L
      ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv : _ →L[𝕜] _))
    fun x y ↦ by
      simp only [comp_add, add_apply, comp_apply, rTensorCompletion_coe, rTensor_apply,
        LinearMap.rTensor_tmul, coe_coe, hermitianDilation_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, evenOddIsometryCompletion_coe_tmul,
        WithLp.toLp_fst, WithLp.toLp_snd, mapLCompletion_coe, mapL_apply, coe_withLpProdMap, coe_id,
        toLinearMap_neg, map_tmul, LinearMap.coe_withLpMap, WithLp.map, LinearMap.prodMap_apply,
        WithLp.ofLp_fst, LinearMap.id_coe, id_eq, WithLp.ofLp_snd, LinearMap.neg_apply,
        adjoint_externalProductBlockCompletion, externalProductBlockCompletion_apply_coe,
        fst_externalProductBlock, map_neg, lTensor_neg, neg_apply, lTensor_apply,
        LinearMap.lTensor_tmul, sub_neg_eq_add, snd_externalProductBlock, adjoint_adjoint]
      refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))) <;>
      simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Completion.coe_add,
        Completion.coe_sub, neg_tmul, Completion.coe_neg] <;>
      abel
  exact congr($h w)

/-- **The even-to-odd part of the graded tensor sum is the external product block.** The graded
tensor sum `D_A ⊗ 1 + Γ ⊗ D_B` maps an even vector `w`, one fixed by the total grading
`(1 ⊕ -1) ⊗ (1 ⊕ -1)`, to the odd vector whose components in `(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` are the
external product block `K` of `A` and `B` applied to the components of `w` in
`(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)`. -/
theorem evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add_of_eq_self
    (A : V₀ →L[𝕜] V₁) (B : W₀ →L[𝕜] W₁)
    {w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))}
    (hw : mapLCompletion
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w = w) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (A.hermitianDilation.rTensorCompletion (WithLp 2 (W₀ × W₁)) w +
          mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2
            (-ContinuousLinearMap.id 𝕜 V₁)) B.hermitianDilation w) =
      WithLp.toLp 2 (0,
        externalProductBlockCompletion A B (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).fst) := by
  rw [evenOddIsometryCompletion_rTensorCompletion_hermitianDilation_add, hermitianDilation_apply,
    mapLCompletion_withLpProdMap_id_neg_apply_eq_self_iff.1 hw, map_zero]

end ContinuousLinearMap
