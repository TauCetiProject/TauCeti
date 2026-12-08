/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExternalProductBlock.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Continuous.WithLpProd

/-!
# Equivariance of the external product block

Let `A, A' : V₀ → V₁` and `B, B' : W₀ → W₁` be bounded operators between Hilbert spaces, and let
`S₀`, `S₁`, `T₀`, `T₁` be unitary operators of `V₀`, `V₁`, `W₀`, `W₁`. If `S₀`, `S₁` carry `A` to
`A'` and `T₀`, `T₁` carry `B` to `B'`,

`A' ∘ S₀ = S₁ ∘ A` and `B' ∘ T₀ = T₁ ∘ B`,

then the tensor products of these unitaries carry the external product block
`[[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]]` (`ContinuousLinearMap.externalProductBlock`) of `A` and
`B` to that of `A'` and `B'`:

`[[A' ⊗ 1, -(1 ⊗ B'†)], [1 ⊗ B', A'† ⊗ 1]] ∘ (S₀ ⊗ T₀ ⊕ S₁ ⊗ T₁) =`
`  (S₁ ⊗ T₀ ⊕ S₀ ⊗ T₁) ∘ [[A ⊗ 1, -(1 ⊗ B†)], [1 ⊗ B, A† ⊗ 1]]`

(`ContinuousLinearMap.externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary`). Unitarity
enters only through the adjoint entries: it makes the adjoints intertwine in the reverse direction,
`A'† ∘ S₁ = S₀ ∘ A†` (`ContinuousLinearMap.adjoint_comp_eq_comp_adjoint_of_mem_unitary`), and the
identity holds for arbitrary operators `S₀`, `S₁`, `T₀`, `T₁` once both the operators and their
adjoints intertwine (`ContinuousLinearMap.externalProductBlock_comp_withLpProdMap_mapL`).

For unitary representations `σV₀`, `σV₁` of a group `G` and `σW₀`, `σW₁` of a group `H`, this says
that the external product block of intertwined operators intertwines the representations
`σV₀ ⊠ σW₀ ⊕ σV₁ ⊠ σW₁` and `σV₁ ⊠ σW₀ ⊕ σV₀ ⊠ σW₁` of `G × H`, built from the external tensor
products `ContRepresentation.externalTensor` and the Hilbert direct sums
`ContRepresentation.withLpProd`
(`ContinuousLinearMap.externalProductBlock_comp_withLpProd_externalTensor`). These are the actions
of `G × H` on the even and odd parts of the graded tensor product, through which the external
product of two equivariant elliptic symbols is equivariant for the product group.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §2, p. 490 (the external product of symbol complexes) and §9 (the product of two
  equivariant elliptic operators).
-/

public section

open scoped TensorProduct

namespace ContinuousLinearMap

variable {𝕜 V₀ V₁ W₀ W₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]

/-- **Adjoints of intertwined operators.** If unitary operators `S₀` and `S₁` carry `A` to `A'`,
`A' ∘ S₀ = S₁ ∘ A`, then they carry the adjoints in the reverse direction:
`A'† ∘ S₁ = S₀ ∘ A†`. -/
theorem adjoint_comp_eq_comp_adjoint_of_mem_unitary {A A' : V₀ →L[𝕜] V₁} {S₀ : V₀ →L[𝕜] V₀}
    {S₁ : V₁ →L[𝕜] V₁} (hS₀ : S₀ ∈ unitary (V₀ →L[𝕜] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[𝕜] V₁))
    (h : A' ∘L S₀ = S₁ ∘L A) : adjoint A' ∘L S₁ = S₀ ∘L adjoint A := by
  have hS₀' : S₀ ∘L adjoint S₀ = 1 := by
    simpa only [star_eq_adjoint, mul_def] using Unitary.mul_star_self_of_mem hS₀
  have hS₁' : adjoint S₁ ∘L S₁ = 1 := by
    simpa only [star_eq_adjoint, mul_def] using Unitary.star_mul_self_of_mem hS₁
  have hA' : A' = S₁ ∘L A ∘L adjoint S₀ := by
    rw [← comp_assoc, ← h, comp_assoc, hS₀', one_def, comp_id]
  rw [hA', adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc, comp_assoc, hS₁', one_def,
    comp_id]

/-- **Intertwining the external product block.** If `S₀`, `S₁` carry `A` to `A'` and `T₀`, `T₁`
carry `B` to `B'`, and the adjoints are carried in the reverse direction, then the tensor
products of these operators carry the external product block of `A` and `B` to that of `A'` and
`B'`. -/
theorem externalProductBlock_comp_withLpProdMap_mapL {A A' : V₀ →L[𝕜] V₁}
    {B B' : W₀ →L[𝕜] W₁} {S₀ : V₀ →L[𝕜] V₀} {S₁ : V₁ →L[𝕜] V₁} {T₀ : W₀ →L[𝕜] W₀}
    {T₁ : W₁ →L[𝕜] W₁} (hA : A' ∘L S₀ = S₁ ∘L A) (hA' : adjoint A' ∘L S₁ = S₀ ∘L adjoint A)
    (hB : B' ∘L T₀ = T₁ ∘L B) (hB' : adjoint B' ∘L T₁ = T₀ ∘L adjoint B) :
    externalProductBlock A' B' ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        externalProductBlock A B := by
  have h₁ : A'.rTensor W₀ ∘L TensorProduct.mapL S₀ T₀ =
      TensorProduct.mapL S₁ T₀ ∘L A.rTensor W₀ := by
    rw [rTensor_comp_mapL, mapL_comp_rTensor, hA]
  have h₂ : (adjoint B').lTensor V₁ ∘L TensorProduct.mapL S₁ T₁ =
      TensorProduct.mapL S₁ T₀ ∘L (adjoint B).lTensor V₁ := by
    rw [lTensor_comp_mapL, mapL_comp_lTensor, hB']
  have h₃ : B'.lTensor V₀ ∘L TensorProduct.mapL S₀ T₀ =
      TensorProduct.mapL S₀ T₁ ∘L B.lTensor V₀ := by
    rw [lTensor_comp_mapL, mapL_comp_lTensor, hB]
  have h₄ : (adjoint A').rTensor W₁ ∘L TensorProduct.mapL S₁ T₁ =
      TensorProduct.mapL S₀ T₁ ∘L (adjoint A).rTensor W₁ := by
    rw [rTensor_comp_mapL, mapL_comp_rTensor, hA']
  ext w : 1
  have e₁ := congr($h₁ w.fst)
  have e₂ := congr($h₂ w.snd)
  have e₃ := congr($h₃ w.fst)
  have e₄ := congr($h₄ w.snd)
  simp only [comp_apply] at e₁ e₂ e₃ e₄
  simp only [comp_apply, externalProductBlock_apply, withLpProdMap_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, map_sub, map_add, e₁, e₂, e₃, e₄]

/-- **Intertwining the external product block by unitaries.** If unitary operators `S₀`, `S₁`
carry `A` to `A'`, `A' ∘ S₀ = S₁ ∘ A`, and unitary operators `T₀`, `T₁` carry `B` to `B'`,
`B' ∘ T₀ = T₁ ∘ B`, then `S₀ ⊗ T₀ ⊕ S₁ ⊗ T₁` and `S₁ ⊗ T₀ ⊕ S₀ ⊗ T₁` carry the external product
block of `A` and `B` to that of `A'` and `B'`. -/
theorem externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary {A A' : V₀ →L[𝕜] V₁}
    {B B' : W₀ →L[𝕜] W₁} {S₀ : V₀ →L[𝕜] V₀} {S₁ : V₁ →L[𝕜] V₁} {T₀ : W₀ →L[𝕜] W₀}
    {T₁ : W₁ →L[𝕜] W₁} (hS₀ : S₀ ∈ unitary (V₀ →L[𝕜] V₀)) (hS₁ : S₁ ∈ unitary (V₁ →L[𝕜] V₁))
    (hT₀ : T₀ ∈ unitary (W₀ →L[𝕜] W₀)) (hT₁ : T₁ ∈ unitary (W₁ →L[𝕜] W₁))
    (hA : A' ∘L S₀ = S₁ ∘L A) (hB : B' ∘L T₀ = T₁ ∘L B) :
    externalProductBlock A' B' ∘L
        (TensorProduct.mapL S₀ T₀).withLpProdMap 2 (TensorProduct.mapL S₁ T₁) =
      (TensorProduct.mapL S₁ T₀).withLpProdMap 2 (TensorProduct.mapL S₀ T₁) ∘L
        externalProductBlock A B :=
  externalProductBlock_comp_withLpProdMap_mapL hA
    (adjoint_comp_eq_comp_adjoint_of_mem_unitary hS₀ hS₁ hA) hB
    (adjoint_comp_eq_comp_adjoint_of_mem_unitary hT₀ hT₁ hB)

/-- **The external product block of intertwiners is an intertwiner.** Let `σV₀`, `σV₁` be unitary
representations of a group `G` and `σW₀`, `σW₁` unitary representations of a group `H`. If
`A' ∘ σV₀ g = σV₁ g ∘ A` and `B' ∘ σW₀ h = σW₁ h ∘ B`, then the external product block carries
the action of `(g, h)` on the even part `(V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁)` to its action on the odd part
`(V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁)`, both being Hilbert direct sums of external tensor products. -/
theorem externalProductBlock_comp_withLpProd_externalTensor {G H : Type*} [Group G] [Group H]
    {σV₀ : ContRepresentation 𝕜 G V₀} {σV₁ : ContRepresentation 𝕜 G V₁}
    {σW₀ : ContRepresentation 𝕜 H W₀} {σW₁ : ContRepresentation 𝕜 H W₁}
    (hσV₀ : σV₀.IsUnitary) (hσV₁ : σV₁.IsUnitary) (hσW₀ : σW₀.IsUnitary)
    (hσW₁ : σW₁.IsUnitary) {A A' : V₀ →L[𝕜] V₁} {B B' : W₀ →L[𝕜] W₁} {g : G} {h : H}
    (hA : A' ∘L σV₀ g = σV₁ g ∘L A) (hB : B' ∘L σW₀ h = σW₁ h ∘L B) :
    externalProductBlock A' B' ∘L
        (σV₀.externalTensor σW₀).withLpProd 2 (σV₁.externalTensor σW₁) (g, h) =
      (σV₁.externalTensor σW₀).withLpProd 2 (σV₀.externalTensor σW₁) (g, h) ∘L
        externalProductBlock A B := by
  simp only [ContRepresentation.withLpProd_apply_eq_withLpProdMap,
    ContRepresentation.externalTensor_apply]
  exact externalProductBlock_comp_withLpProdMap_mapL_of_mem_unitary (hσV₀.mem_unitary g)
    (hσV₁.mem_unitary g) (hσW₀.mem_unitary h) (hσW₁.mem_unitary h) hA hB

end ContinuousLinearMap
