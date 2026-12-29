/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.RightSMul
import TauCeti.Algebra.Category.CommAlgCat.RightAction

/-!
# Comodule algebras are actions in the opposite category of algebras

Let `H` be a commutative Hopf algebra over `R`. In the opposite category of commutative
`R`-algebras, `H` is a group object. The coaction of a right comodule algebra `A` over `H` is a
right action of this group object on `A`, and `g • x = x · g⁻¹` is a left action. This file proves
that every left action arises in this way from exactly one comodule algebra structure, and that the
equivariant morphisms are the colinear algebra homomorphisms.

## Main declarations

* `TauCeti.ComoduleAlgebra.coordinateModObj`: the left action of a comodule algebra.
* `TauCeti.ComoduleAlgebra.rightSMul_coordinateModObj`: the right action of this left action is the
  coaction.
* `TauCeti.ComoduleAlgebra.coordinateModObjEquiv`: comodule algebra structures on `A` are left
  actions on `A` in the opposite category.
* `AlgHom.coordinateModObj_isModHom_iff`: a morphism is equivariant if and only if the algebra
  homomorphism is colinear.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

section Bialgebra

variable (R H A : Type u) [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

private theorem lift_one_comp_op_ofHom_coactAlgHom {Z : (CommAlgCat.{u} R)ᵒᵖ}
    (x : Z ⟶ op (CommAlgCat.of R A)) (e : Z ⟶ 𝟙_ _) :
    lift x (e ≫ MonObj.one (X := op (CommAlgCat.of R H))) ≫
      (CommAlgCat.ofHom (coactAlgHom R H A)).op = x := by
  have h := lift x e ≫= (coactAlgHom R H A).whiskerLeft_one_comp_op_ofHom_eq_iff.mpr (by
    rw [toLinearMap_coactAlgHom, Comodule.lTensor_counit_comp_coact])
  simpa using h

private theorem lift_mul_comp_op_ofHom_coactAlgHom {Z : (CommAlgCat.{u} R)ᵒᵖ}
    (x : Z ⟶ op (CommAlgCat.of R A)) (g h : Z ⟶ op (CommAlgCat.of R H)) :
    lift (lift x g ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op) h ≫
        (CommAlgCat.ofHom (coactAlgHom R H A)).op =
      lift x (g * h) ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op := by
  have h := lift (lift x g) h ≫=
    (coactAlgHom R H A).op_ofHom_whiskerRight_comp_op_ofHom_eq_iff.mpr (by
      rw [toLinearMap_coactAlgHom, Comodule.coassoc])
  simpa only [Category.assoc, lift_whiskerRight_assoc,
    lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, Hom.mul_def] using h

end Bialgebra

variable (R H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

section CoordinateModObj

variable [ComoduleAlgebra R H A]

/-- The left action on the opposite coordinate algebra, obtained from the right action by
inverting the group coordinate. -/
@[instance_reducible]
def coordinateModObj : ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) where
  smul := lift (snd _ _) (fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, comp_lift_assoc,
      GrpObj.comp_inv, whiskerRight_snd, whiskerRight_fst]
    rw [Hom.inv_def, Category.assoc, GrpObj.one_inv]
    simpa only [leftUnitor_hom] using
      lift_one_comp_op_ofHom_coactAlgHom R H A (snd (𝟙_ _) _) (fst (𝟙_ _) _)
  mul_smul := by
    have hmul : fst (op (CommAlgCat.of R H) ⊗ op (CommAlgCat.of R H))
        (op (CommAlgCat.of R A)) ≫ MonObj.mul =
        (fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _) := by
      rw [← MonObj.comp_mul, MonObj.mul_eq_mul]
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, comp_lift_assoc, whiskerRight_snd, whiskerRight_fst,
      GrpObj.comp_inv, whiskerLeft_fst, whiskerLeft_snd,
      hmul, mul_inv_rev]
    exact (lift_mul_comp_op_ofHom_coactAlgHom R H A (snd _ _)
      (fst _ _ ≫ snd _ _)⁻¹ (fst _ _ ≫ fst _ _)⁻¹).symm

/-- The action morphism of `coordinateModObj` is the coaction after inverting the group
coordinate. -/
theorem coordinateModObj_smul :
    (coordinateModObj R H A).smul =
      lift (snd _ _) (fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (coactAlgHom R H A)).op :=
  (rfl)

/-- The right action `x · g = g⁻¹ • x` of `coordinateModObj` is the coaction. -/
theorem rightSMul_coordinateModObj :
    letI := coordinateModObj R H A
    ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) =
      (CommAlgCat.ofHom (coactAlgHom R H A)).op := by
  let := coordinateModObj R H A
  rw [ModObj.rightSMul_def, Hom.smul_def, coordinateModObj_smul]
  simp only [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, inv_inv, lift_fst_snd,
    Category.id_comp]

end CoordinateModObj

section OfModObj

variable [ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))]

/-- The coordinate map of the right action of a left action on the opposite coordinate algebra. -/
private def coactOfModObj : A →ₐ[R] A ⊗[R] H :=
  (ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))).unop.hom

private theorem op_ofHom_coactOfModObj :
    (CommAlgCat.ofHom (coactOfModObj R H A)).op =
      ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) :=
  rfl

/-- The comodule algebra of a left action on the opposite coordinate algebra. -/
@[instance_reducible]
private def ofModObj : ComoduleAlgebra R H A where
  coact := (coactOfModObj R H A).toLinearMap
  coassoc := (coactOfModObj R H A).op_ofHom_whiskerRight_comp_op_ofHom_eq_iff.mp <| by
    rw [op_ofHom_coactOfModObj]
    exact ModObj.rightSMul_whiskerRight_comp_rightSMul _ _
  lTensor_counit_comp_coact :=
    (coactOfModObj R H A).whiskerLeft_one_comp_op_ofHom_eq_iff.mp <| by
      rw [op_ofHom_coactOfModObj]
      exact ModObj.whiskerLeft_one_comp_rightSMul _ _
  coact_one := map_one (coactOfModObj R H A)
  coact_mul := map_mul (coactOfModObj R H A)

private theorem op_ofHom_coactAlgHom_ofModObj :
    letI := ofModObj R H A
    (CommAlgCat.ofHom (coactAlgHom R H A)).op =
      ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) := by
  let := ofModObj R H A
  have h : coactAlgHom R H A = coactOfModObj R H A := AlgHom.ext fun a ↦ coactAlgHom_apply a
  rw [h, op_ofHom_coactOfModObj]

end OfModObj

/-- **Comodule algebra structures are left actions on the opposite coordinate algebra.** -/
def coordinateModObjEquiv :
    ComoduleAlgebra R H A ≃ ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) where
  toFun _ := coordinateModObj R H A
  invFun _ := ofModObj R H A
  left_inv _ := by
    let := coordinateModObj R H A
    -- `CommAlgCat.ofHom` and `Quiver.Hom.op` cancel with `unop.hom` by definition.
    have h : coactOfModObj R H A = coactAlgHom R H A :=
      congrArg (fun f ↦ f.unop.hom) (rightSMul_coordinateModObj R H A)
    exact ComoduleAlgebra.ext <| Comodule.ext <| LinearMap.ext fun a ↦
      (AlgHom.congr_fun h a).trans (coactAlgHom_apply a)
  right_inv _ := by
    let := ofModObj R H A
    refine ModObj.ext _ _ ((coordinateModObj_smul R H A).trans ?_)
    rw [op_ofHom_coactAlgHom_ofModObj, ModObj.lift_snd_inv_fst_comp_rightSMul]

/-- The action attached to a coaction by `coordinateModObjEquiv` is `coordinateModObj`. -/
@[simp]
theorem coordinateModObjEquiv_apply (c : ComoduleAlgebra R H A) :
    coordinateModObjEquiv R H A c = letI := c; coordinateModObj R H A :=
  (rfl)

/-- The coaction attached to the action `coordinateModObj` is the original one. -/
@[simp]
theorem coordinateModObjEquiv_symm_coordinateModObj [c : ComoduleAlgebra R H A] :
    (coordinateModObjEquiv R H A).symm (coordinateModObj R H A) = c :=
  (coordinateModObjEquiv R H A).symm_apply_apply c

/-- The coaction attached to a left action is the right action `x · g = g⁻¹ • x`. -/
theorem op_ofHom_coactAlgHom_coordinateModObjEquiv_symm
    [m : ModObj (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))] :
    letI := (coordinateModObjEquiv R H A).symm m
    (CommAlgCat.ofHom (coactAlgHom R H A)).op =
      ModObj.rightSMul (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) :=
  op_ofHom_coactAlgHom_ofModObj R H A

variable {R H A} [ComoduleAlgebra R H A] {B : Type u} [CommRing B] [Algebra R B]
  [ComoduleAlgebra R H B]

/-- **Equivariant morphisms in the opposite category of algebras are colinear algebra
homomorphisms.** -/
theorem _root_.AlgHom.coordinateModObj_isModHom_iff (f : A →ₐ[R] B) :
    letI := coordinateModObj R H A
    letI := coordinateModObj R H B
    IsModHom (op (CommAlgCat.of R H)) (CommAlgCat.ofHom f).op ↔
      (coactAlgHom R H B).comp f =
        (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (coactAlgHom R H A) := by
  let := coordinateModObj R H A
  let := coordinateModObj R H B
  rw [← ModObj.rightSMul_comp_eq_iff_isModHom, rightSMul_coordinateModObj,
    rightSMul_coordinateModObj]
  -- In the opposite category of algebras, the two composites are the two composites of algebra
  -- homomorphisms in the reverse order, and `f ▷ _` is `f ⊗ id`.
  exact ⟨fun h ↦ congrArg (fun g ↦ g.unop.hom) h,
    fun h ↦ Quiver.Hom.unop_inj (CommAlgCat.hom_ext h)⟩

end

end TauCeti.ComoduleAlgebra
