/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.TensorProduct

/-!
# The contracted product and tensor products

Let `A` be a commutative comodule algebra over a commutative bialgebra `H`, and let `V` and `W` be
comodules over `H`. The multiplication of `A` gives a morphism from the tensor product of the
contracted products `(A ⊗ V)^{co H}` and `(A ⊗ W)^{co H}` to the contracted product
`(A ⊗ (V ⊗ W))^{co H}`. It sends `(a ⊗ v) ⊗ (b ⊗ w)` to `ab ⊗ (v ⊗ w)`.

If `A` is the algebra of a torsor, then this morphism is an isomorphism. After the faithfully flat
base change to `A` it becomes the isomorphism `(A ⊗ V) ⊗[A] (A ⊗ W) ≃ A ⊗ (V ⊗ W)`.

## Main definitions and results

* `TauCeti.ComoduleAlgebra.contractedProductTensorHom`: the morphism above.
* `TauCeti.ComoduleAlgebra.contractedProductTensorHom_map`: it is natural in both comodules.
* `TauCeti.ComoduleAlgebra.contractedProductTensorEquiv`: it is an isomorphism for a torsor.

## References

* P. Deligne, J. S. Milne, *Tannakian Categories*, in Hodge Cycles, Motives, and Shimura
  Varieties, Lecture Notes in Mathematics 900, Springer, 1982, §3.
-/

public section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange tmulBaseChange_apply)

namespace TauCeti.ComoduleAlgebra

open Comodule (coact tensorCombine)

attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor

section Hom

variable {R H A B V W V' W' : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  [AddCommMonoid V'] [Module R V'] [Comodule R H V']
  [AddCommMonoid W'] [Module R W'] [Comodule R H W']
  (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)

/-- The product of two elements of contracted products lies in the contracted product of the tensor
product. -/
theorem distribBaseChange_symm_tmul_mem_contractedProduct {x : A ⊗[R] V}
    (hx : x ∈ contractedProduct B V hB) {y : A ⊗[R] W} (hy : y ∈ contractedProduct B W hB) :
    (distribBaseChange R A V W).symm (x ⊗ₜ y) ∈ contractedProduct B (V ⊗[R] W) hB := by
  rw [mem_contractedProduct, ← Comodule.tensor_coact] at hx hy ⊢
  rw [← tmulBaseChange_apply, Comodule.coact_tmulBaseChange]
  rw [hx, hy]
  simp [Comodule.tensorCombine_tmul_tmul]


variable (V W) in
/-- **The tensor comparison map for the contracted product.** The morphism from the tensor product
over `B` of the contracted products with `V` and `W` to the contracted product with `V ⊗ W`.
It sends
`(a ⊗ v) ⊗ (b ⊗ w)` to `ab ⊗ (v ⊗ w)`. -/
noncomputable def contractedProductTensorHom :
    contractedProduct B V hB ⊗[B] contractedProduct B W hB →ₗ[B]
      contractedProduct B (V ⊗[R] W) hB :=
  TensorProduct.lift <| LinearMap.restrictScalarsRange₂
    (contractedProduct B V hB).subtype (contractedProduct B W hB).subtype
    (contractedProduct B (V ⊗[R] W) hB).subtype Subtype.val_injective
    (tmulBaseChange R A V W) (fun x y =>
      ⟨⟨_, distribBaseChange_symm_tmul_mem_contractedProduct hB x.property y.property⟩,
        (tmulBaseChange_apply (x : A ⊗[R] V) (y : A ⊗[R] W)).symm⟩)


@[simp]
theorem coe_contractedProductTensorHom_tmul (x : contractedProduct B V hB)
    (y : contractedProduct B W hB) :
    (contractedProductTensorHom V W hB (x ⊗ₜ y) : A ⊗[R] (V ⊗[R] W)) =
      (distribBaseChange R A V W).symm ((x : A ⊗[R] V) ⊗ₜ (y : A ⊗[R] W)) :=
  by
    rw [← tmulBaseChange_apply, contractedProductTensorHom, TensorProduct.lift.tmul]
    exact LinearMap.restrictScalarsRange₂_apply (contractedProduct B V hB).subtype
      (contractedProduct B W hB).subtype (contractedProduct B (V ⊗[R] W) hB).subtype
      Subtype.val_injective (tmulBaseChange R A V W) _ x y

/-- The morphism `TauCeti.ComoduleAlgebra.contractedProductTensorHom` is natural in both
comodules. -/
theorem contractedProductTensorHom_map (f : Comodule.Hom R H V V') (g : Comodule.Hom R H W W')
    (z : contractedProduct B V hB ⊗[B] contractedProduct B W hB) :
    contractedProductTensorHom V' W' hB
        (TensorProduct.map (contractedProductMap hB f) (contractedProductMap hB g) z) =
      contractedProductMap hB (Comodule.Hom.tensorMap f g)
        (contractedProductTensorHom V W hB z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    apply Subtype.ext
    simp only [TensorProduct.map_tmul, coe_contractedProductTensorHom_tmul,
      coe_contractedProductMap]
    simpa only [LinearMap.baseChange_eq_lTensor, Comodule.Hom.tensorMap_toLinearMap] using
      (TensorProduct.AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange
        f.toLinearMap g.toLinearMap x.val y.val)

end Hom

section Torsor

variable {R H A B V W : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W] [Comodule R H W]
  {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}

omit [Module.FaithfullyFlat B A] in
/-- After the base change to `A`, the morphism `contractedProductTensorHom` is the isomorphism
`(A ⊗ V) ⊗[A] (A ⊗ W) ≃ A ⊗ (V ⊗ W)`. -/
theorem baseChangeContractedProductEquiv_lTensor_contractedProductTensorHom [Module.Flat B A]
    (hβ : Function.Bijective (galoisMap B hB))
    (z : A ⊗[B] (contractedProduct B V hB ⊗[B] contractedProduct B W hB)) :
    baseChangeContractedProductEquiv (V ⊗[R] W) hβ
        ((contractedProductTensorHom V W hB).lTensor A z) =
      (distribBaseChange R A V W).symm
        (TensorProduct.congr (baseChangeContractedProductEquiv V hβ)
          (baseChangeContractedProductEquiv W hβ) (distribBaseChange B A _ _ z)) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a z =>
    induction z with
    | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
    | tmul x y =>
      simp [LinearMap.lTensor_tmul, baseChangeContractedProductEquiv_tmul,
        ← TensorProduct.smul_tmul']

/-- For a torsor, the morphism `contractedProductTensorHom` is bijective. -/
theorem contractedProductTensorHom_bijective (hβ : Function.Bijective (galoisMap B hB)) :
    Function.Bijective (contractedProductTensorHom V W hB) := by
  -- The lemmas on faithfully flat modules need additive groups.
  let _ : AddCommGroup (contractedProduct B V hB) := Module.addCommMonoidToAddCommGroup B
  let _ : AddCommGroup (contractedProduct B (V ⊗[R] W) hB) := Module.addCommMonoidToAddCommGroup B
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective B A,
    ← (baseChangeContractedProductEquiv (V ⊗[R] W) hβ).bijective.of_comp_iff']
  refine (congrArg Function.Bijective (funext
    (baseChangeContractedProductEquiv_lTensor_contractedProductTensorHom hβ))).mpr ?_
  exact ((distribBaseChange B A _ _).trans ((TensorProduct.congr
    (baseChangeContractedProductEquiv V hβ) (baseChangeContractedProductEquiv W hβ)).trans
      (distribBaseChange R A V W).symm)).bijective

/-- **The contracted product of a torsor respects tensor products.** For a torsor, the contracted
product with `V ⊗ W` is the tensor product over `B` of the contracted products with `V` and `W`. -/
noncomputable def contractedProductTensorEquiv (hβ : Function.Bijective (galoisMap B hB)) :
    contractedProduct B V hB ⊗[B] contractedProduct B W hB ≃ₗ[B]
      contractedProduct B (V ⊗[R] W) hB :=
  LinearEquiv.ofBijective _ (contractedProductTensorHom_bijective hβ)

@[simp]
theorem contractedProductTensorEquiv_apply (hβ : Function.Bijective (galoisMap B hB))
    (z : contractedProduct B V hB ⊗[B] contractedProduct B W hB) :
    contractedProductTensorEquiv hβ z = contractedProductTensorHom V W hB z := by
  rw [contractedProductTensorEquiv, LinearEquiv.ofBijective_apply]

@[simp]
theorem contractedProductTensorEquiv_symm_apply_apply
    (hβ : Function.Bijective (galoisMap B hB))
    (z : contractedProduct B V hB ⊗[B] contractedProduct B W hB) :
    (contractedProductTensorEquiv hβ).symm (contractedProductTensorHom V W hB z) = z := by
  rw [← contractedProductTensorEquiv_apply hβ, LinearEquiv.symm_apply_apply]

@[simp]
theorem contractedProductTensorEquiv_apply_symm_apply
    (hβ : Function.Bijective (galoisMap B hB))
    (y : contractedProduct B (V ⊗[R] W) hB) :
    contractedProductTensorHom V W hB ((contractedProductTensorEquiv hβ).symm y) = y := by
  rw [← contractedProductTensorEquiv_apply hβ, LinearEquiv.apply_symm_apply]

end Torsor

end TauCeti.ComoduleAlgebra
