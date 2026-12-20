/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.ContractedProduct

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
open TensorProduct.AlgebraTensorModule (distribBaseChange)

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

variable (R A V W) in
/-- The map `(a ⊗ v) ⊗ (b ⊗ w) ↦ ab ⊗ (v ⊗ w)`, as an `R`-linear map. -/
private noncomputable def mulTensor : (A ⊗[R] V) ⊗[R] (A ⊗[R] W) →ₗ[R] A ⊗[R] (V ⊗[R] W) :=
  TensorProduct.map (LinearMap.mul' R A) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A V A W).toLinearMap

private theorem mulTensor_tmul (x : A ⊗[R] V) (y : A ⊗[R] W) :
    mulTensor R A V W (x ⊗ₜ y) = (distribBaseChange R A V W).symm (x ⊗ₜ y) := by
  induction x with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b w => simp [mulTensor]

omit [ComoduleAlgebra R H A] [Comodule R H V] [Comodule R H W] in
/-- The map `mulTensor` is compatible with the combination of coefficients. This uses that `H` is
commutative. -/
private theorem map_mulTensor_tensorCombine (p q : A ⊗[R] H) (r : V ⊗[R] H) (s : W ⊗[R] H) :
    TensorProduct.map (mulTensor R A V W) LinearMap.id
        (tensorCombine (tensorCombine (p ⊗ₜ[R] r) ⊗ₜ[R] tensorCombine (q ⊗ₜ[R] s))) =
      tensorCombine ((p * q) ⊗ₜ[R] tensorCombine (r ⊗ₜ[R] s)) := by
  induction p with
  | add p p' hp hp' => simp only [TensorProduct.add_tmul, add_mul, map_add, hp, hp']
  | tmul a h =>
    induction q with
    | add q q' hq hq' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, map_add, hq, hq']
    | tmul b h' =>
      induction r with
      | add r r' hr hr' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hr, hr']
      | tmul v k =>
        induction s with
        | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
        | tmul w k' => simp [mulTensor, mul_mul_mul_comm]

private theorem coact_mulTensor_tmul (x : A ⊗[R] V) (y : A ⊗[R] W) :
    coact (R := R) (C := H) (mulTensor R A V W (x ⊗ₜ y)) =
      TensorProduct.map (mulTensor R A V W) LinearMap.id
        (tensorCombine (coact (R := R) (C := H) x ⊗ₜ[R] coact (R := R) (C := H) y)) := by
  induction x with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b w =>
      have h : mulTensor R A V W ((a ⊗ₜ v) ⊗ₜ (b ⊗ₜ w)) = (a * b) ⊗ₜ (v ⊗ₜ w) := by simp [mulTensor]
      rw [h]
      simp only [Comodule.tensor_coact, Comodule.tensorCoact_tmul, map_mulTensor_tensorCombine]
      rw [← coactAlgHom_apply, map_mul, coactAlgHom_apply, coactAlgHom_apply]

/-- The product of two elements of contracted products lies in the contracted product of the tensor
product. -/
theorem distribBaseChange_symm_tmul_mem_contractedProduct {x : A ⊗[R] V}
    (hx : x ∈ contractedProduct B V hB) {y : A ⊗[R] W} (hy : y ∈ contractedProduct B W hB) :
    (distribBaseChange R A V W).symm (x ⊗ₜ y) ∈ contractedProduct B (V ⊗[R] W) hB := by
  rw [mem_contractedProduct, ← Comodule.tensor_coact] at hx hy ⊢
  rw [← mulTensor_tmul, coact_mulTensor_tmul, hx, hy, Comodule.tensorCombine_tmul_tmul, mul_one,
    TensorProduct.map_tmul, LinearMap.id_apply]

variable (V W) in
/-- **The contracted product is lax monoidal.** The morphism from the tensor product over `B` of the
contracted products with `V` and `W` to the contracted product with `V ⊗ W`. It sends
`(a ⊗ v) ⊗ (b ⊗ w)` to `ab ⊗ (v ⊗ w)`. -/
noncomputable def contractedProductTensorHom :
    contractedProduct B V hB ⊗[B] contractedProduct B W hB →ₗ[B]
      contractedProduct B (V ⊗[R] W) hB :=
  TensorProduct.lift <| LinearMap.mk₂ B
    (fun x y ↦ ⟨(distribBaseChange R A V W).symm ((x : A ⊗[R] V) ⊗ₜ (y : A ⊗[R] W)),
      distribBaseChange_symm_tmul_mem_contractedProduct hB x.property y.property⟩)
    (fun x x' y ↦ Subtype.ext <| by
      simp only [Submodule.coe_add, TensorProduct.add_tmul, map_add])
    (fun b x y ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, ← algebraMap_smul A b, ← TensorProduct.smul_tmul', map_smul])
    (fun x y y' ↦ Subtype.ext <| by
      simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add])
    (fun b x y ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, ← algebraMap_smul A b, TensorProduct.tmul_smul, map_smul])

@[simp]
theorem coe_contractedProductTensorHom_tmul (x : contractedProduct B V hB)
    (y : contractedProduct B W hB) :
    (contractedProductTensorHom V W hB (x ⊗ₜ y) : A ⊗[R] (V ⊗[R] W)) =
      (distribBaseChange R A V W).symm ((x : A ⊗[R] V) ⊗ₜ (y : A ⊗[R] W)) :=
  (rfl)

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
    refine Subtype.ext ?_
    rw [TensorProduct.map_tmul, coe_contractedProductTensorHom_tmul, coe_contractedProductMap,
      coe_contractedProductMap, coe_contractedProductMap, coe_contractedProductTensorHom_tmul]
    generalize (x : A ⊗[R] V) = x
    generalize (y : A ⊗[R] W) = y
    induction x with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul a v =>
      induction y with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b w => simp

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
      rw [LinearMap.lTensor_tmul, baseChangeContractedProductEquiv_tmul,
        coe_contractedProductTensorHom_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
        baseChangeContractedProductEquiv_tmul,
        baseChangeContractedProductEquiv_tmul, one_smul, ← TensorProduct.smul_tmul', map_smul]

/-- For a torsor, the morphism `contractedProductTensorHom` is bijective. -/
theorem bijective_contractedProductTensorHom (hβ : Function.Bijective (galoisMap B hB)) :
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
  LinearEquiv.ofBijective _ (bijective_contractedProductTensorHom hβ)

@[simp]
theorem contractedProductTensorEquiv_apply (hβ : Function.Bijective (galoisMap B hB))
    (z : contractedProduct B V hB ⊗[B] contractedProduct B W hB) :
    contractedProductTensorEquiv hβ z = contractedProductTensorHom V W hB z :=
  (rfl)

end Torsor

end TauCeti.ComoduleAlgebra
