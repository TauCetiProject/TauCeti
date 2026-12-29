/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# The right-module relative-tensor pseudofunctor

For a monoid object `A` in a monoidal category `C`, let `Mod-A` be the category of right
`A`-modules. An `(A, B)`-bimodule `V` induces the relative-tensor functor
`- ⊗_A V : Mod-A ⥤ Mod-B`. These functors, the transformations induced by bimodule maps, and
the regular and composition isomorphisms form `Bimod.rightModTensorPseudofunctor` from the
bicategory of monoids and bimodules to `Cat`.

Consequently, an adjoint equivalence of monoid objects induces
`Bicategory.Equivalence.rightModTensorEquivalence`, an equivalence of their right-module
categories. Its unit and counit are the images of the bimodule unit and counit under the
pseudofunctor, so their triangle identity is inherited from
`Pseudofunctor.mapEquivalence`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs **205**, AMS, 2015; Definitions 7.8.21 and 7.8.25, Exercise 7.8.28 and
  Proposition 7.11.1.
-/

public section

universe v u

open CategoryTheory MonoidalOpposite Limits
open CategoryTheory.Bicategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

attribute [local instance] monBicategory

section RightModTensorPseudofunctor

private theorem rightModTensorMap_id {A B : Mon C} (V : Bimod A B) :
    rightModTensorMap (𝟙 V) = 𝟙 (rightModTensor V) :=
  (rightModTensorFunctor A B).map_id V

private theorem comp_eq_tensorBimod {A B D : Mon C} (V : Bimod A B) (W : Bimod B D) :
    @CategoryStruct.comp (Mon C) (monBicategory (C := C)).toCategoryStruct A B D V W =
      V.tensorBimod W :=
  rfl

private theorem id_eq_regular (A : Mon C) :
    @CategoryStruct.id (Mon C) (monBicategory (C := C)).toCategoryStruct A = regular A :=
  rfl

private theorem whiskerLeft_eq {A B D : Mon C} (V : Bimod A B)
    {W W' : Bimod B D} (f : W ⟶ W') :
    @Bicategory.whiskerLeft (Mon C) (monBicategory (C := C)) A B D V W W' f =
      whiskerLeft V f :=
  rfl

private theorem whiskerRight_eq {A B D : Mon C} {V V' : Bimod A B}
    (f : V ⟶ V') (W : Bimod B D) :
    @Bicategory.whiskerRight (Mon C) (monBicategory (C := C)) A B D V V' f W =
      whiskerRight f W :=
  rfl

private theorem associator_hom_eq {A B D E : Mon C} (V : Bimod A B) (W : Bimod B D)
    (U : Bimod D E) :
    (@Bicategory.associator (Mon C) (monBicategory (C := C)) A B D E V W U).hom =
      (associatorBimod V W U).hom :=
  rfl

private theorem leftUnitor_hom_eq {A B : Mon C} (V : Bimod A B) :
    (@Bicategory.leftUnitor (Mon C) (monBicategory (C := C)) A B V).hom =
      (leftUnitorBimod V).hom :=
  rfl

private theorem rightUnitor_hom_eq {A B : Mon C} (V : Bimod A B) :
    (@Bicategory.rightUnitor (Mon C) (monBicategory (C := C)) A B V).hom =
      (rightUnitorBimod V).hom :=
  rfl

/-- The pseudofunctor from monoids and bimodules to right-module categories that sends an
`(A, B)`-bimodule `V` to the relative-tensor functor `- ⊗_A V`. -/
-- Its body is exposed so that the types of the projection lemmas and of
-- `Bicategory.Equivalence.rightModTensorEquivalence` reduce to the specified module categories
-- and relative-tensor functors.
@[expose]
noncomputable def rightModTensorPseudofunctor : Mon C ⥤ᵖ Cat where
  obj A := Cat.of (Mod Cᴹᵒᵖ (mop A.X))
  map V := (rightModTensor V).toCatHom
  map₂ f := (rightModTensorMap f).toCatHom₂
  mapId A := Cat.Hom.isoMk (rightModTensorRegularIso A)
  mapComp V W := Cat.Hom.isoMk (rightModTensorCompIso V W).symm
  map₂_whisker_left := by
    intro A B D V W W' f
    apply Cat.Hom₂.ext
    rw [← cancel_epi (rightModTensorCompIso V W).hom]
    simp only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Cat.Hom.toNatTrans_comp, NatTrans.toCatHom₂_toNatTrans,
      Iso.hom_inv_id_assoc]
    have h := (rightModTensorCompIso_hom_naturality (𝟙 V) f).symm
    rw [rightModTensorMap_id, id_whiskerRight_bimod, Category.id_comp] at h
    simp only [comp_eq_tensorBimod, whiskerLeft_eq]
    simpa only [Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft,
      Functor.whiskerRight_id', Category.id_comp, Cat.whiskerLeft_toNatTrans,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor] using h
  map₂_whisker_right := by
    intro A B D V V' f W
    apply Cat.Hom₂.ext
    rw [← cancel_epi (rightModTensorCompIso V W).hom]
    simp only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Cat.Hom.toNatTrans_comp, NatTrans.toCatHom₂_toNatTrans,
      Iso.hom_inv_id_assoc]
    have h := (rightModTensorCompIso_hom_naturality f (𝟙 W)).symm
    rw [rightModTensorMap_id, whiskerLeft_id_bimod, Category.comp_id] at h
    simp only [comp_eq_tensorBimod, whiskerRight_eq]
    simpa only [Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft,
      Functor.whiskerLeft_id', Category.comp_id, Cat.whiskerRight_toNatTrans,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor] using h
  map₂_associator := by
    intro A B D E V W U
    apply Cat.Hom₂.ext
    simp only [comp_eq_tensorBimod, associator_hom_eq]
    rw [← cancel_epi (rightModTensorCompIso (V.tensorBimod W) U).hom]
    rw [← cancel_epi
      (Functor.whiskerRight (rightModTensorCompIso V W).hom (rightModTensor U))]
    simpa only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
      Cat.whiskerLeft_toNatTrans, ← Functor.whiskerRight_comp_assoc, Iso.hom_inv_id,
      Functor.whiskerRight_id', Category.id_comp] using
        rightModTensorCompIso_hom_pentagon V W U
  map₂_left_unitor := by
    intro A B V
    apply Cat.Hom₂.ext
    simp only [id_eq_regular, leftUnitor_hom_eq]
    rw [← cancel_epi (rightModTensorCompIso (regular A) V).hom]
    simpa only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans] using
        rightModTensorCompIso_hom_rightModTensorMap_leftUnitorBimod_hom V
  map₂_right_unitor := by
    intro A B V
    apply Cat.Hom₂.ext
    simp only [id_eq_regular, rightUnitor_hom_eq]
    rw [← cancel_epi (rightModTensorCompIso V (regular B)).hom]
    simpa only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans] using
        rightModTensorCompIso_hom_rightModTensorMap_rightUnitorBimod_hom V

end RightModTensorPseudofunctor

end Bimod

namespace CategoryTheory.Bicategory.Equivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A B : Mon C}

attribute [local instance] Bimod.monBicategory

/-- An adjoint equivalence of monoid objects induces an equivalence of their right-module
categories by relative tensor product. -/
-- Exposing only this consumer lets the formula lemmas below state its specified functor,
-- inverse, unit and counit without transports between definitionally equal categories.
@[expose]
noncomputable def rightModTensorEquivalence (e : A ≌ B) :
    Mod Cᴹᵒᵖ (mop A.X) ≌ Mod Cᴹᵒᵖ (mop B.X) :=
  ((Bimod.rightModTensorPseudofunctor (C := C)).mapEquivalence e).toEquivalence

@[simp]
theorem rightModTensorEquivalence_functor (e : A ≌ B) :
    e.rightModTensorEquivalence.functor = Bimod.rightModTensor e.hom :=
  (rfl)

@[simp]
theorem rightModTensorEquivalence_inverse (e : A ≌ B) :
    e.rightModTensorEquivalence.inverse = Bimod.rightModTensor e.inv :=
  (rfl)

/-- The unit compares the identity functor with tensoring successively by the two sides of the
adjoint equivalence. -/
theorem rightModTensorEquivalence_unitIso (e : A ≌ B) :
    e.rightModTensorEquivalence.unitIso =
      (Bimod.rightModTensorRegularIso A).symm ≪≫
        (Bimod.rightModTensorFunctor A A).mapIso e.unit ≪≫
          (Bimod.rightModTensorCompIso e.hom e.inv).symm := by
  unfold rightModTensorEquivalence
  rw [Bicategory.Equivalence.toEquivalence_unitIso, Pseudofunctor.mapEquivalence_unit]
  rfl

/-- The counit compares tensoring successively by the inverse and forward bimodules with the
identity functor. -/
theorem rightModTensorEquivalence_counitIso (e : A ≌ B) :
    e.rightModTensorEquivalence.counitIso =
      Bimod.rightModTensorCompIso e.inv e.hom ≪≫
        (Bimod.rightModTensorFunctor B B).mapIso e.counit ≪≫
          Bimod.rightModTensorRegularIso B := by
  unfold rightModTensorEquivalence
  rw [Bicategory.Equivalence.toEquivalence_counitIso, Pseudofunctor.mapEquivalence_counit]
  rfl

end CategoryTheory.Bicategory.Equivalence
