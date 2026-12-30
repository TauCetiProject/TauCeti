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
pseudofunctor, composed with the regular and composition isomorphisms, so their triangle identity
is inherited from `Pseudofunctor.mapEquivalence`. The characteristic lemmas
`Bimod.rightModTensorPseudofunctor_obj`, `Bimod.rightModTensorPseudofunctor_map_toFunctor`,
`Bimod.rightModTensorPseudofunctor_map₂_toNatTrans` and the `mapId`/`mapComp` lemmas identify the
data of the pseudofunctor with the relative-tensor API.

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

/-- The pseudofunctor from monoids and bimodules to right-module categories that sends an
`(A, B)`-bimodule `V` to the relative-tensor functor `- ⊗_A V`. -/
-- Its body is exposed so that the types of the characteristic lemmas below and of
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
    simp only [monBicategory_comp, monBicategory_whiskerLeft]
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
    simp only [monBicategory_comp, monBicategory_whiskerRight]
    simpa only [Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft,
      Functor.whiskerLeft_id', Category.comp_id, Cat.whiskerRight_toNatTrans,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor] using h
  map₂_associator := by
    intro A B D E V W U
    apply Cat.Hom₂.ext
    simp only [monBicategory_comp, monBicategory_associator_hom]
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
    simp only [monBicategory_id, monBicategory_leftUnitor_hom]
    rw [← cancel_epi (rightModTensorCompIso (regular A) V).hom]
    simpa only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans] using
        rightModTensorCompIso_hom_rightModTensorMap_leftUnitorBimod_hom V
  map₂_right_unitor := by
    intro A B V
    apply Cat.Hom₂.ext
    simp only [monBicategory_id, monBicategory_rightUnitor_hom]
    rw [← cancel_epi (rightModTensorCompIso V (regular B)).hom]
    simpa only [Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.hom_inv_id_assoc, Cat.Hom.toNatTrans_comp,
      NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor,
      Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans] using
        rightModTensorCompIso_hom_rightModTensorMap_rightUnitorBimod_hom V

/-- The pseudofunctor sends a monoid `A` to the category of right `A`-modules. -/
@[simp]
theorem rightModTensorPseudofunctor_obj (A : Mon C) :
    (rightModTensorPseudofunctor (C := C)).obj A = Cat.of (Mod Cᴹᵒᵖ (mop A.X)) :=
  (rfl)

/-- The pseudofunctor sends a bimodule `V` to the relative-tensor functor `- ⊗_A V`. -/
@[simp]
theorem rightModTensorPseudofunctor_map_toFunctor {A B : Mon C} (V : Bimod A B) :
    ((rightModTensorPseudofunctor (C := C)).map V).toFunctor = rightModTensor V :=
  (rfl)

/-- The pseudofunctor sends a bimodule map `f` to the induced transformation of relative-tensor
functors. -/
@[simp]
theorem rightModTensorPseudofunctor_map₂_toNatTrans {A B : Mon C} {V W : Bimod A B}
    (f : V ⟶ W) :
    ((rightModTensorPseudofunctor (C := C)).map₂ f).toNatTrans = rightModTensorMap f :=
  (rfl)

/-- The identity comparison of the pseudofunctor is the regular-bimodule isomorphism
`- ⊗_A A ≅ 𝟭`. -/
@[simp]
theorem rightModTensorPseudofunctor_mapId_hom_toNatTrans (A : Mon C) :
    ((rightModTensorPseudofunctor (C := C)).mapId A).hom.toNatTrans =
      (rightModTensorRegularIso A).hom :=
  (rfl)

/-- The inverse identity comparison of the pseudofunctor is the inverse regular-bimodule
isomorphism `𝟭 ≅ - ⊗_A A`. -/
@[simp]
theorem rightModTensorPseudofunctor_mapId_inv_toNatTrans (A : Mon C) :
    ((rightModTensorPseudofunctor (C := C)).mapId A).inv.toNatTrans =
      (rightModTensorRegularIso A).inv :=
  (rfl)

/-- The composition comparison of the pseudofunctor is the inverse of the composition isomorphism
`(- ⊗_A V) ⊗_B W ≅ - ⊗_A (V ⊗_B W)`. -/
@[simp]
theorem rightModTensorPseudofunctor_mapComp_hom_toNatTrans {A B D : Mon C} (V : Bimod A B)
    (W : Bimod B D) :
    ((rightModTensorPseudofunctor (C := C)).mapComp V W).hom.toNatTrans =
      (rightModTensorCompIso V W).inv :=
  (rfl)

/-- The inverse composition comparison of the pseudofunctor is the composition isomorphism
`(- ⊗_A V) ⊗_B W ≅ - ⊗_A (V ⊗_B W)`. -/
@[simp]
theorem rightModTensorPseudofunctor_mapComp_inv_toNatTrans {A B D : Mon C} (V : Bimod A B)
    (W : Bimod B D) :
    ((rightModTensorPseudofunctor (C := C)).mapComp V W).inv.toNatTrans =
      (rightModTensorCompIso V W).hom :=
  (rfl)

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
-- The body is exposed so that the formula lemmas below can state the functor, inverse, unit and
-- counit without transports between definitionally equal categories.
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

/-- The unit is the inverse regular-bimodule isomorphism `𝟭 ≅ - ⊗_A A`, followed by the map
induced by `e.unit` and the inverse composition isomorphism
`- ⊗_A (e.hom ⊗_B e.inv) ≅ (- ⊗_A e.hom) ⊗_B e.inv`. -/
@[simp]
theorem rightModTensorEquivalence_unitIso (e : A ≌ B) :
    e.rightModTensorEquivalence.unitIso =
      (Bimod.rightModTensorRegularIso A).symm ≪≫
        (Bimod.rightModTensorFunctor A A).mapIso e.unit ≪≫
          (Bimod.rightModTensorCompIso e.hom e.inv).symm := by
  unfold rightModTensorEquivalence
  rw [Bicategory.Equivalence.toEquivalence_unitIso, Pseudofunctor.mapEquivalence_unit]
  -- The remaining step is definitional, and rewriting cannot reach it: after `toEquivalence` is
  -- unfolded, the isomorphism is taken in the functor category of the underlying module
  -- categories, while `Cat.Hom.toNatIso_hom` and the characteristic lemmas of
  -- `rightModTensorPseudofunctor` are stated in the hom-categories of `Cat`. The two category
  -- instances agree only definitionally, so `rw [Cat.Hom.toNatIso_hom]` finds no occurrence of its
  -- pattern. This `rfl` pushes `Cat.Hom.toNatIso` through `≪≫` and `Iso.symm`, unfolds the
  -- `mapId`, `map₂` and `mapComp` fields of `rightModTensorPseudofunctor` (the `Cat.Hom.isoMk` of
  -- the regular and composition isomorphisms, and `rightModTensorMap`), and identifies `𝟙 A` and
  -- `e.hom ≫ e.inv` in `Bimod.monBicategory` with `regular A` and `tensorBimod`
  -- (`Bimod.monBicategory_id`, `Bimod.monBicategory_comp`).
  rfl

/-- The counit is the composition isomorphism `(- ⊗_B e.inv) ⊗_A e.hom ≅ - ⊗_B (e.inv ⊗_A e.hom)`,
followed by the map induced by `e.counit` and the regular-bimodule isomorphism `- ⊗_B B ≅ 𝟭`. -/
@[simp]
theorem rightModTensorEquivalence_counitIso (e : A ≌ B) :
    e.rightModTensorEquivalence.counitIso =
      Bimod.rightModTensorCompIso e.inv e.hom ≪≫
        (Bimod.rightModTensorFunctor B B).mapIso e.counit ≪≫
          Bimod.rightModTensorRegularIso B := by
  unfold rightModTensorEquivalence
  rw [Bicategory.Equivalence.toEquivalence_counitIso, Pseudofunctor.mapEquivalence_counit]
  -- As in `rightModTensorEquivalence_unitIso`, this `rfl` is the definitional step through
  -- `Cat.Hom.toNatIso`, the fields of `rightModTensorPseudofunctor` and the identity and
  -- composition of `Bimod.monBicategory`, which rewriting cannot reach across the two category
  -- instances.
  rfl

end CategoryTheory.Bicategory.Equivalence
