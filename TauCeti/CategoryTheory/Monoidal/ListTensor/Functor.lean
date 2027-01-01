/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Strong monoidal functors and ordered tensor products

A strong monoidal functor `F` carries the ordered tensor product of a list of objects to the ordered
tensor product of their images, naturally in the family of objects.

## Main definitions

* `CategoryTheory.Functor.mapListTensorIso`: the isomorphism
  `F (X a₁ ⊗ (X a₂ ⊗ ⋯)) ≅ F (X a₁) ⊗ (F (X a₂) ⊗ ⋯)`.

## Main results

* `CategoryTheory.Functor.mapListTensorIso_hom_naturality`: it is natural in the family `X`.
-/

public section

open TauCeti

namespace CategoryTheory.Functor

open MonoidalCategory

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {ι : Type w}

/-- A strong monoidal functor `F` carries the ordered tensor product of a list of objects to the
ordered tensor product of their images. -/
def mapListTensorIso (X : ι → C) :
    ∀ l : List ι, F.obj (listTensor X l) ≅ listTensor (fun a ↦ F.obj (X a)) l
  | [] => (Monoidal.εIso F).symm
  | a :: l => (Monoidal.μIso F (X a) (listTensor X l)).symm ≪≫
      whiskerLeftIso (F.obj (X a)) (mapListTensorIso X l)

/-- On the empty list, `F.mapListTensorIso` is the comparison `F (𝟙) ≅ 𝟙`. -/
@[simp]
lemma mapListTensorIso_nil (X : ι → C) :
    F.mapListTensorIso X [] = (Monoidal.εIso F).symm :=
  (rfl)

/-- On `a :: l`, `F.mapListTensorIso` splits off the first factor. -/
@[simp]
lemma mapListTensorIso_cons (X : ι → C) (a : ι) (l : List ι) :
    F.mapListTensorIso X (a :: l) = (Monoidal.μIso F (X a) (listTensor X l)).symm ≪≫
      whiskerLeftIso (F.obj (X a)) (F.mapListTensorIso X l) :=
  (rfl)

/-- The comparison of `F` with ordered tensor products is natural in the family of objects. -/
@[reassoc]
lemma mapListTensorIso_hom_naturality {X Y : ι → C} (f : ∀ a, X a ⟶ Y a) (l : List ι) :
    F.map (listTensorMap f l) ≫ (F.mapListTensorIso Y l).hom =
      (F.mapListTensorIso X l).hom ≫ listTensorMap (fun a ↦ F.map (f a)) l := by
  induction l with
  | nil => simp [listTensorMap_nil]
  | cons a l ih =>
    simp only [listTensorMap_cons, mapListTensorIso_cons, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Monoidal.μIso_inv, Category.assoc]
    rw [← OplaxMonoidal.δ_natural_assoc, tensorHom_def, Category.assoc, tensorHom_def,
      ← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_comp,
      whisker_exchange_assoc]

end CategoryTheory.Functor
