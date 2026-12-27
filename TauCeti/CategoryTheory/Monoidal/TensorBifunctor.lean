/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Multifunctor

/-!
# Associators of bifunctors isomorphic to a tensor product

Let `C` be a monoidal category and let `e : T ≅ curriedTensor C` be an isomorphism from a bifunctor
`T : C ⥤ C ⥤ C` to the tensor product of `C`. Then `T` is associative up to a natural isomorphism
`CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor e`, the transport of the associator of
`C` along `e`. It satisfies the pentagon identity. It satisfies the triangle identity for all unit
isomorphisms of `T` that correspond to the unitors of `C`, and the hexagon identities for every
isomorphism `T X Y ≅ T Y X` that corresponds to a braiding of `C`.

This is for a bifunctor with its own definition, such as a left derived tensor product, that is
compared with the tensor product of a monoidal category which is constructed in a different way.

## Main declarations

* `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor`: the associator of `T`.
* `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_hom_comp`: `e` takes it to the
  associator of `C`.
* `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_pentagon`,
  `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_triangle`,
  `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_leftUnitor`,
  `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_hexagon_forward`,
  `CategoryTheory.MonoidalCategory.associatorOfIsoCurriedTensor_hexagon_reverse`: the coherence
  identities.
-/

public section

noncomputable section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : C ⥤ C ⥤ C} (e : T ≅ curriedTensor C)

/-- The associator `T (T X Y) Z ≅ T X (T Y Z)` of a bifunctor `T` isomorphic to the tensor product
of `C`, transported from the associator of `C`. -/
def associatorOfIsoCurriedTensor : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T :=
  ((bifunctorComp₁₂Functor.mapIso e).app T ≪≫
      (bifunctorComp₁₂Functor.obj (curriedTensor C)).mapIso e) ≪≫
    curriedAssociatorNatIso C ≪≫
      ((bifunctorComp₂₃Functor.obj T).mapIso e ≪≫
        (bifunctorComp₂₃Functor.mapIso e).app (curriedTensor C)).symm

/-- The component `T X Y ≅ X ⊗ Y` of `e`. -/
private def component (X Y : C) : (T.obj X).obj Y ≅ X ⊗ Y := (e.app X).app Y

private lemma component_hom (X Y : C) : (component e X Y).hom = (e.hom.app X).app Y := rfl

private lemma component_inv (X Y : C) : (component e X Y).inv = (e.inv.app X).app Y := rfl

private lemma map_app_eq {X X' : C} (f : X ⟶ X') (Y : C) :
    (T.map f).app Y = (component e X Y).hom ≫ f ▷ Y ≫ (component e X' Y).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact NatTrans.congr_app (e.hom.naturality f) Y

private lemma obj_map_eq (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (T.obj X).map g = (component e X Y).hom ≫ X ◁ g ≫ (component e X Y').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (e.hom.app X).naturality g

/-- The associator of `T`, computed in the tensor product of `C`. -/
private lemma associatorOfIsoCurriedTensor_app (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).app X).app Y).app Z =
      component e _ Z ≪≫ whiskerRightIso (component e X Y) Z ≪≫ α_ X Y Z ≪≫
        (whiskerLeftIso X (component e Y Z)).symm ≪≫ (component e X _).symm := by
  ext
  have h₁ : (T.map (component e X Y).hom).app Z ≫ (component e (X ⊗ Y) Z).hom =
      (component e _ Z).hom ≫ (component e X Y).hom ▷ Z := by simp [map_app_eq e]
  have h₂ : (component e X (Y ⊗ Z)).inv ≫ (T.obj X).map (component e Y Z).inv =
      X ◁ (component e Y Z).inv ≫ (component e X _).inv := by simp [obj_map_eq e]
  simp only [component_hom, component_inv] at h₁ h₂
  simp [associatorOfIsoCurriedTensor, component_hom, component_inv, h₂, reassoc_of% h₁]

private lemma associatorOfIsoCurriedTensor_hom_eq (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).hom.app X).app Y).app Z =
      (component e _ Z).hom ≫ (component e X Y).hom ▷ Z ≫ (α_ X Y Z).hom ≫
        X ◁ (component e Y Z).inv ≫ (component e X _).inv :=
  (congrArg Iso.hom (associatorOfIsoCurriedTensor_app e X Y Z)).trans (by simp)

private lemma associatorOfIsoCurriedTensor_inv_eq (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).inv.app X).app Y).app Z =
      (component e X _).hom ≫ X ◁ (component e Y Z).hom ≫ (α_ X Y Z).inv ≫
        (component e X Y).inv ▷ Z ≫ (component e _ Z).inv :=
  (congrArg Iso.inv (associatorOfIsoCurriedTensor_app e X Y Z)).trans (by simp)

/-- The isomorphism `e : T ≅ curriedTensor C` takes the associator of `T` to that of `C`. -/
@[reassoc]
theorem associatorOfIsoCurriedTensor_hom_comp (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).hom.app X).app Y).app Z ≫
        (T.obj X).map ((e.hom.app Y).app Z) ≫ (e.hom.app X).app (Y ⊗ Z) =
      (T.map ((e.hom.app X).app Y)).app Z ≫ (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom := by
  simp [← component_hom, associatorOfIsoCurriedTensor_hom_eq, map_app_eq e, obj_map_eq e]

/-- The associator of `T` satisfies the pentagon identity. -/
@[reassoc]
theorem associatorOfIsoCurriedTensor_pentagon (W X Y Z : C) :
    (T.map ((((associatorOfIsoCurriedTensor e).hom.app W).app X).app Y)).app Z ≫
        (((associatorOfIsoCurriedTensor e).hom.app W).app ((T.obj X).obj Y)).app Z ≫
          (T.obj W).map ((((associatorOfIsoCurriedTensor e).hom.app X).app Y).app Z) =
      (((associatorOfIsoCurriedTensor e).hom.app ((T.obj W).obj X)).app Y).app Z ≫
        (((associatorOfIsoCurriedTensor e).hom.app W).app X).app ((T.obj Y).obj Z) := by
  simp [associatorOfIsoCurriedTensor_hom_eq, map_app_eq e, obj_map_eq e, whisker_exchange_assoc]

/-- The triangle identity for the associator of `T` and unit morphisms `l`, `r` of `T` that
correspond to the unitors of `C`. -/
theorem associatorOfIsoCurriedTensor_triangle {X Y : C} {l : (T.obj (𝟙_ C)).obj Y ⟶ Y}
    {r : (T.obj X).obj (𝟙_ C) ⟶ X} (hl : (e.hom.app (𝟙_ C)).app Y ≫ (λ_ Y).hom = l)
    (hr : (e.hom.app X).app (𝟙_ C) ≫ (ρ_ X).hom = r) :
    (((associatorOfIsoCurriedTensor e).hom.app X).app (𝟙_ C)).app Y ≫ (T.obj X).map l =
      (T.map r).app Y := by
  subst hl hr
  simp [← component_hom, associatorOfIsoCurriedTensor_hom_eq, map_app_eq e, obj_map_eq e]

/-- The associator of `T` is compatible with morphisms `T 𝟙 X ⟶ X` that correspond to the left
unitor of `C`. -/
theorem associatorOfIsoCurriedTensor_leftUnitor {X Y : C} {l : (T.obj (𝟙_ C)).obj X ⟶ X}
    {l' : (T.obj (𝟙_ C)).obj ((T.obj X).obj Y) ⟶ (T.obj X).obj Y}
    (hl : (e.hom.app (𝟙_ C)).app X ≫ (λ_ X).hom = l)
    (hl' : (e.hom.app (𝟙_ C)).app ((T.obj X).obj Y) ≫ (λ_ _).hom = l') :
    (((associatorOfIsoCurriedTensor e).hom.app (𝟙_ C)).app X).app Y ≫ l' = (T.map l).app Y := by
  subst hl hl'
  simp [← component_hom, associatorOfIsoCurriedTensor_hom_eq, map_app_eq e]

section Braided

variable [BraidedCategory C] {b : ∀ X Y : C, (T.obj X).obj Y ⟶ (T.obj Y).obj X}
  (hb : ∀ X Y : C, (e.hom.app X).app Y ≫ (β_ X Y).hom = b X Y ≫ (e.hom.app Y).app X)

include hb

private lemma braiding_eq (X Y : C) :
    b X Y = (component e X Y).hom ≫ (β_ X Y).hom ≫ (component e Y X).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (hb X Y).symm

/-- The first hexagon identity for the associator of `T` and morphisms `T X Y ⟶ T Y X` that
correspond to the braiding of `C`. -/
theorem associatorOfIsoCurriedTensor_hexagon_forward (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).hom.app X).app Y).app Z ≫ b X ((T.obj Y).obj Z) ≫
        (((associatorOfIsoCurriedTensor e).hom.app Y).app Z).app X =
      (T.map (b X Y)).app Z ≫ (((associatorOfIsoCurriedTensor e).hom.app Y).app X).app Z ≫
        (T.obj Y).map (b X Z) := by
  simp [associatorOfIsoCurriedTensor_hom_eq, map_app_eq e, obj_map_eq e, braiding_eq e hb]

/-- The second hexagon identity for the associator of `T` and morphisms `T X Y ⟶ T Y X` that
correspond to the braiding of `C`. -/
theorem associatorOfIsoCurriedTensor_hexagon_reverse (X Y Z : C) :
    (((associatorOfIsoCurriedTensor e).inv.app X).app Y).app Z ≫ b ((T.obj X).obj Y) Z ≫
        (((associatorOfIsoCurriedTensor e).inv.app Z).app X).app Y =
      (T.obj X).map (b Y Z) ≫ (((associatorOfIsoCurriedTensor e).inv.app X).app Z).app Y ≫
        (T.map (b X Z)).app Y := by
  simp [associatorOfIsoCurriedTensor_inv_eq, map_app_eq e, obj_map_eq e, braiding_eq e hb]

end Braided

end CategoryTheory.MonoidalCategory
