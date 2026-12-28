/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommBialgCat

/-!
# Right actions in the opposite category of commutative algebras

Let `H` be a commutative bialgebra and `A` a commutative algebra over `R`. In the opposite category
of commutative `R`-algebras, `H` is a monoid object and an algebra homomorphism `c : A → A ⊗ H` is a
morphism `A ⊗ H ⟶ A`. This file proves that the unit law and the associativity law of a right action
for this morphism are the counit law and the coassociativity law for the linear map `c`.

## Main declarations

* `AlgHom.whiskerLeft_one_comp_op_ofHom_eq_iff`: the unit law is the counit law.
* `AlgHom.op_ofHom_whiskerRight_comp_op_ofHom_eq_iff`: the associativity law is the coassociativity
  law.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

universe u

variable {R H A : Type u} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]

/-- The unit law of a right action is the counit law of its coordinate map. -/
theorem AlgHom.whiskerLeft_one_comp_op_ofHom_eq_iff (c : A →ₐ[R] A ⊗[R] H) :
    (op (CommAlgCat.of R A)) ◁ MonObj.one (X := op (CommAlgCat.of R H)) ≫
        (CommAlgCat.ofHom c).op = (ρ_ (op (CommAlgCat.of R A))).hom ↔
      Coalgebra.counit.lTensor A ∘ₗ c.toLinearMap = (TensorProduct.mk R A R).flip 1 := by
  -- Opposite morphisms and their tensor unitors reduce to the coordinate algebra maps.
  refine ⟨fun h ↦ LinearMap.ext fun a ↦ ?_, fun h ↦ Quiver.Hom.unop_inj <|
    CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ ?_⟩
  · exact AlgHom.congr_fun (congrArg (fun f ↦ f.unop.hom) h) a
  · exact LinearMap.congr_fun h a

/-- The associativity law of a right action is the coassociativity law of its coordinate map. -/
theorem AlgHom.op_ofHom_whiskerRight_comp_op_ofHom_eq_iff (c : A →ₐ[R] A ⊗[R] H) :
    MonoidalCategoryStruct.whiskerRight (X₁ := op (CommAlgCat.of R A) ⊗ op (CommAlgCat.of R H))
        (CommAlgCat.ofHom c).op (op (CommAlgCat.of R H)) ≫ (CommAlgCat.ofHom c).op =
        (α_ (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)) (op (CommAlgCat.of R H))).hom ≫
          (op (CommAlgCat.of R A)) ◁ MonObj.mul ≫ (CommAlgCat.ofHom c).op ↔
      TensorProduct.assoc R A H H ∘ₗ c.toLinearMap.rTensor H ∘ₗ c.toLinearMap =
        Coalgebra.comul.lTensor A ∘ₗ c.toLinearMap := by
  -- The opposite associator becomes the inverse tensor associator on coordinates.
  refine ⟨fun h ↦ LinearMap.ext fun a ↦ ?_, fun h ↦ Quiver.Hom.unop_inj <|
    CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ ?_⟩
  · exact (LinearEquiv.eq_symm_apply (TensorProduct.assoc R A H H)).mp
      (AlgHom.congr_fun (congrArg (fun f ↦ f.unop.hom) h) a)
  · exact (LinearEquiv.eq_symm_apply (TensorProduct.assoc R A H H)).mpr
      (LinearMap.congr_fun h a)
