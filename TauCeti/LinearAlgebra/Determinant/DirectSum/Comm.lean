/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum

/-!
# Exchanging the factors of the gathered determinant lines

For finite-dimensional spaces `U₁, V₁, U₂, V₂`, the isomorphism
`TauCeti.detLineTensorDualProdEquiv`

`(det U₁ ⊗ (det V₁)^*) ⊗ (det U₂ ⊗ (det V₂)^*) ≃ det (U₁ × U₂) ⊗ (det (V₁ × V₂))^*`

gathers the determinant lines and the dual determinant lines of two pairs of spaces. It is
associative without a sign (`TauCeti.congr_detLineCongr_prodAssoc_detLineTensorDualProdEquiv`).
This file proves that it is commutative up to the Koszul sign of the two exchanges: transporting
along the swaps `U₁ × U₂ ≃ U₂ × U₁` and `V₁ × V₂ ≃ V₂ × V₁` takes the gathered tensor of
`x₁ ⊗ x₂` to `(-1) ^ (dim U₁ * dim U₂ + dim V₁ * dim V₂)` times the gathered tensor of `x₂ ⊗ x₁`
(`TauCeti.congr_detLineCongr_prodComm_detLineTensorDualProdEquiv`). The sign is that of
exchanging the factors of `TauCeti.detLineProdEquiv`
(`TauCeti.detLineCongr_prodComm_detLineProdEquiv`) on each of the two lines; for the dual lines it
is `TauCeti.detLineDualProdEquiv_comm`.

When the products `U₁ × U₂` and `U₂ × U₁` are identified with spaces `W` and `W'` by isomorphisms
`g` and `g'` that agree up to an isomorphism `e : W ≃ W'` and the swap, the same sign compares the
two transported gathered tensors
(`TauCeti.rTensor_detLineCongr_detLineTensorDualProdEquiv_comm`). This is the form in which the
stabilized kernels of two operators glued in the two orders are compared, and it gives the
commutativity law of the determinant-line isomorphism of linear gluing
(`ContinuousLinearMap.detLineGluingEquiv_comm`).

## Main results

* `TauCeti.detLineDualProdEquiv_comm`: exchanging the factors of the dual product costs
  `(-1) ^ (dim V₁ * dim V₂)`.
* `TauCeti.congr_detLineCongr_prodComm_detLineTensorDualProdEquiv`: exchanging the two pairs of
  the gathering isomorphism costs `(-1) ^ (dim U₁ * dim U₂ + dim V₁ * dim V₂)`.
* `TauCeti.rTensor_detLineCongr_detLineTensorDualProdEquiv_comm`: the same, transported along
  compatible identifications of the products.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, [arXiv:1304.6368](https://arxiv.org/abs/1304.6368) (the canonical
  isomorphisms of determinant lines and their sign conventions).
-/

public section

open Module TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] {U₁ V₁ U₂ V₂ : Type*} [AddCommGroup U₁] [Module K U₁]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
  [FiniteDimensional K U₁] [FiniteDimensional K V₁] [FiniteDimensional K U₂]
  [FiniteDimensional K V₂]

/-- **Exchanging the factors of the dual product** multiplies `TauCeti.detLineDualProdEquiv` by
`(-1) ^ (dim V₁ * dim V₂)`: the product of the functionals `φ₁` and `φ₂` on `det (V₁ × V₂)`,
pulled back to `det (V₂ × V₁)` along the swap, is `(-1) ^ (dim V₁ * dim V₂)` times the product of
`φ₂` and `φ₁`. -/
theorem detLineDualProdEquiv_comm (φ₁ : Dual K (detLine K V₁)) (φ₂ : Dual K (detLine K V₂)) :
    (LinearEquiv.prodComm K V₁ V₂).detLineCongr.symm.dualMap
        (detLineDualProdEquiv K V₁ V₂ (φ₁ ⊗ₜ φ₂)) =
      (-1 : K) ^ (finrank K V₁ * finrank K V₂) • detLineDualProdEquiv K V₂ V₁ (φ₂ ⊗ₜ φ₁) := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨t, rfl⟩ := (detLineProdEquiv K V₂ V₁).surjective w
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c₂ c₁ =>
    rw [LinearEquiv.dualMap_apply, LinearEquiv.detLineCongr_symm, LinearEquiv.symm_prodComm,
      detLineCongr_prodComm_detLineProdEquiv, map_smul, comm_tmul, detLineDualProdEquiv_tmul_apply,
      LinearMap.smul_apply, detLineDualProdEquiv_tmul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm (finrank K V₂), mul_comm (φ₁ c₁)]

/-- **Exchanging the two pairs of `TauCeti.detLineTensorDualProdEquiv`.** Transporting the gathered
tensor of `x₁ ⊗ x₂` along the swaps `U₁ × U₂ ≃ U₂ × U₁` and `V₁ × V₂ ≃ V₂ × V₁` gives
`(-1) ^ (dim U₁ * dim U₂ + dim V₁ * dim V₂)` times the gathered tensor of `x₂ ⊗ x₁`: each of the
two lines contributes the sign of exchanging the factors of a product. -/
theorem congr_detLineCongr_prodComm_detLineTensorDualProdEquiv
    (x₁ : detLine K U₁ ⊗[K] Dual K (detLine K V₁)) (x₂ : detLine K U₂ ⊗[K] Dual K (detLine K V₂)) :
    TensorProduct.congr (LinearEquiv.prodComm K U₁ U₂).detLineCongr
        (LinearEquiv.prodComm K V₁ V₂).detLineCongr.symm.dualMap
        (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂)) =
      (-1 : K) ^ (finrank K U₁ * finrank K U₂ + finrank K V₁ * finrank K V₂) •
        detLineTensorDualProdEquiv K U₂ V₂ U₁ V₁ (x₂ ⊗ₜ x₁) := by
  induction x₁ using TensorProduct.inductionOn with
  | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht, smul_add]
  | tmul a₁ φ₁ =>
    induction x₂ using TensorProduct.inductionOn with
    | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht, smul_add]
    | tmul a₂ φ₂ =>
      rw [detLineTensorDualProdEquiv_tmul, detLineTensorDualProdEquiv_tmul, congr_tmul,
        detLineCongr_prodComm_detLineProdEquiv, comm_tmul, detLineDualProdEquiv_comm,
        smul_tmul_smul, pow_add]

variable {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- **Exchanging the two pairs along identifications of the products.** Let `g : U₁ × U₂ ≃ W` and
`g' : U₂ × U₁ ≃ W'` identify the two products with spaces `W` and `W'`, compatibly with an
isomorphism `e : W ≃ W'`: `g' (u₂, u₁) = e (g (u₁, u₂))`. Gathering `x₂ ⊗ x₁` and transporting
along `g'` gives `(-1) ^ (dim U₁ * dim U₂ + dim V₁ * dim V₂)` times the gathered tensor of
`x₁ ⊗ x₂` transported along `g`, then along `e` and the swap `V₁ × V₂ ≃ V₂ × V₁`. -/
theorem rTensor_detLineCongr_detLineTensorDualProdEquiv_comm (g : (U₁ × U₂) ≃ₗ[K] W)
    (g' : (U₂ × U₁) ≃ₗ[K] W') (e : W ≃ₗ[K] W') (he : ∀ u₁ u₂, g' (u₂, u₁) = e (g (u₁, u₂)))
    (x₁ : detLine K U₁ ⊗[K] Dual K (detLine K V₁)) (x₂ : detLine K U₂ ⊗[K] Dual K (detLine K V₂)) :
    LinearEquiv.rTensor _ g'.detLineCongr (detLineTensorDualProdEquiv K U₂ V₂ U₁ V₁ (x₂ ⊗ₜ x₁)) =
      (-1 : K) ^ (finrank K U₁ * finrank K U₂ + finrank K V₁ * finrank K V₂) •
        TensorProduct.congr e.detLineCongr
          (LinearEquiv.prodComm K V₁ V₂).detLineCongr.symm.dualMap
          (LinearEquiv.rTensor _ g.detLineCongr
            (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂))) := by
  have : FiniteDimensional K W := g.finiteDimensional
  have : FiniteDimensional K W' := g'.finiteDimensional
  -- The sign squares to one, so the exchange law can be solved for the gathered tensor of
  -- `x₂ ⊗ x₁`.
  have hA : detLineTensorDualProdEquiv K U₂ V₂ U₁ V₁ (x₂ ⊗ₜ x₁) =
      (-1 : K) ^ (finrank K U₁ * finrank K U₂ + finrank K V₁ * finrank K V₂) •
        TensorProduct.congr (LinearEquiv.prodComm K U₁ U₂).detLineCongr
          (LinearEquiv.prodComm K V₁ V₂).detLineCongr.symm.dualMap
          (detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂)) := by
    rw [congr_detLineCongr_prodComm_detLineTensorDualProdEquiv, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  rw [hA, map_smul]
  congr 1
  generalize detLineTensorDualProdEquiv K U₁ V₁ U₂ V₂ (x₁ ⊗ₜ x₂) = z
  -- The isomorphisms compose to the same isomorphism `U₁ × U₂ ≃ W'`.
  have hc : (LinearEquiv.prodComm K U₁ U₂).trans g' = g.trans e := by
    ext ⟨u₁, u₂⟩ : 1
    simpa using he u₁ u₂
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a φ =>
    have ha := congr($(congrArg LinearEquiv.detLineCongr hc) a)
    simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_apply] at ha
    simp [ha]

end TauCeti
