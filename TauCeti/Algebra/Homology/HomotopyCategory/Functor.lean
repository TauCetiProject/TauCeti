/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import TauCeti.CategoryTheory.Shift.CommShift.Basic

/-!
# Functors induced on homotopy categories

For an additive functor `F : V ⥤ W`, Mathlib's `CategoryTheory.Functor.mapHomotopyCategory`
is the functor induced on homotopy categories and
`CategoryTheory.Functor.mapHomotopyCategoryFactors` identifies its composite with the quotient
functor. This file records computation rules for working with them on the images of complexes.

For additive functors `F₁ : V ⥤ W`, `G₁ : W ⥤ W'` and `H₁ : V ⥤ W'` with `e : F₁ ⋙ G₁ ≅ H₁`,
Mathlib's `CategoryTheory.Functor.mapHomotopyCategoryCompIso` identifies the induced functors on
homotopy categories; it is induced from `CategoryTheory.Functor.mapHomologicalComplexCompIso`,
and the file also records its components on the class of a complex.

## Main results

* `CategoryTheory.Functor.mapHomotopyCategory_obj_quotient_obj`: the induced functor sends the
  image of a complex `K` to the image of `F` applied to `K`, a definitional equality usable with
  `dsimp` to match objects that Mathlib's `CategoryTheory.Functor.mapHomotopyCategory_obj`
  presents as structures.
* `CategoryTheory.Functor.mapHomotopyCategoryFactors_inv_app`: the inverse of the identification
  is the identity on every complex, dual to Mathlib's
  `CategoryTheory.Functor.mapHomotopyCategoryFactors_hom_app`.
* `HomotopyCategory.quotient_functor_map`: a morphism of complexes sent to the homotopy category
  by the quotient functor `CategoryTheory.Quotient.functor` of the homotopy relation, the form in
  which it appears in the naturality goals of `CategoryTheory.Quotient.natTransLift`, is its image
  under `HomotopyCategory.quotient`, so that lemmas such as Mathlib's
  `CategoryTheory.Functor.mapHomotopyCategory_map` apply.
* `CategoryTheory.Functor.mapHomotopyCategoryCompIso_hom_app_quotient_obj`,
  `CategoryTheory.Functor.mapHomotopyCategoryCompIso_inv_app_quotient_obj`: on the class of a
  complex, the comparison and its inverse are the classes of the homological-complex comparisons;
  for cochain complexes indexed by `ℤ` the comparison commutes with the shifts
  (`CategoryTheory.Functor.mapHomotopyCategoryCompIso_hom_commShift`).
* `CategoryTheory.NatTrans.mapHomotopyCategory_app_quotient_obj`: on the class of a complex `K`,
  the transformation induced by `τ : F ⟶ G` is the class of `τ` applied termwise to `K`, and
  `CategoryTheory.NatIso.mapHomotopyCategory_hom`: the forward transformation of the isomorphism
  induced by `e : F ≅ G` is the transformation induced by `e.hom`.
* `CategoryTheory.NatTrans.mapHomotopyCategory_commShift`: for cochain complexes indexed by `ℤ`,
  the transformation `CategoryTheory.NatTrans.mapHomotopyCategory τ` induced by `τ : F ⟶ G`
  commutes with the shifts.
-/

public section

open CategoryTheory

namespace HomotopyCategory

variable {ι : Type*} {V : Type*} [Category* V] [Preadditive V] {c : ComplexShape ι}

/-- A morphism of complexes sent to the homotopy category by the quotient functor
`Quotient.functor` of the homotopy relation is its image under `HomotopyCategory.quotient`. -/
lemma quotient_functor_map {K L : HomologicalComplex V c} (f : K ⟶ L) :
    (Quotient.functor (homotopic V c)).map f = (quotient V c).map f :=
  rfl

end HomotopyCategory

namespace CategoryTheory.Functor

variable {ι : Type*} {V W : Type*} [Category* V] [Preadditive V] [Category* W] [Preadditive W]
  (F : V ⥤ W) [F.Additive] {c : ComplexShape ι}

/-- The functor `Functor.mapHomotopyCategory` sends the image of a complex `K` in the homotopy
category to the image of `F` applied to `K`. -/
lemma mapHomotopyCategory_obj_quotient_obj (K : HomologicalComplex V c) :
    (F.mapHomotopyCategory c).obj ((HomotopyCategory.quotient V c).obj K) =
      (HomotopyCategory.quotient W c).obj ((F.mapHomologicalComplex c).obj K) :=
  rfl

/-- The inverse of `Functor.mapHomotopyCategoryFactors` is the identity on every complex. -/
lemma mapHomotopyCategoryFactors_inv_app (K : HomologicalComplex V c) :
    (F.mapHomotopyCategoryFactors c).inv.app K =
      𝟙 ((HomotopyCategory.quotient W c).obj ((F.mapHomologicalComplex c).obj K)) :=
  rfl

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {ι : Type*} (c : ComplexShape ι)
  {V W W' : Type*} [Category* V] [Category* W] [Category* W'] [Preadditive V]
  [Preadditive W] [Preadditive W'] {F₁ : V ⥤ W} {G₁ : W ⥤ W'} {H₁ : V ⥤ W'} (e : F₁ ⋙ G₁ ≅ H₁)
  [F₁.Additive] [G₁.Additive] [H₁.Additive]

/-- On the class of a complex, `mapHomotopyCategoryCompIso` is the class of the
homological-complex comparison `mapHomologicalComplexCompIso`. -/
@[simp]
lemma mapHomotopyCategoryCompIso_hom_app_quotient_obj (K : HomologicalComplex V c) :
    (mapHomotopyCategoryCompIso e c).hom.app ((HomotopyCategory.quotient V c).obj K) =
      (HomotopyCategory.quotient W' c).map ((mapHomologicalComplexCompIso e c).hom.app K) :=
  Quotient.natTransLift_app _ _ _ _ K

/-- On the class of a complex, the inverse of `mapHomotopyCategoryCompIso` is the class of the
inverse of `mapHomologicalComplexCompIso`. -/
@[simp]
lemma mapHomotopyCategoryCompIso_inv_app_quotient_obj (K : HomologicalComplex V c) :
    (mapHomotopyCategoryCompIso e c).inv.app ((HomotopyCategory.quotient V c).obj K) =
      (HomotopyCategory.quotient W' c).map ((mapHomologicalComplexCompIso e c).inv.app K) :=
  Quotient.natTransLift_app _ _ _ _ K

/-- For cochain complexes indexed by `ℤ`, the comparison `mapHomotopyCategoryCompIso e` commutes
with the shifts. -/
instance mapHomotopyCategoryCompIso_hom_commShift :
    NatTrans.CommShift (mapHomotopyCategoryCompIso e (.up ℤ)).hom ℤ := by
  have h : whiskerLeft (HomotopyCategory.quotient V (.up ℤ))
      (mapHomotopyCategoryCompIso e (.up ℤ)).hom =
      (associator _ _ _).inv ≫ whiskerRight (F₁.mapHomotopyCategoryFactors _).hom _ ≫
        (associator _ _ _).hom ≫ whiskerLeft _ (G₁.mapHomotopyCategoryFactors _).hom ≫
        (associator _ _ _).inv ≫ whiskerRight (mapHomologicalComplexCompIso e (.up ℤ)).hom _ ≫
        (H₁.mapHomotopyCategoryFactors _).inv := by
    ext K
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      associator_inv_app, mapHomotopyCategoryCompIso_hom_app_quotient_obj,
      mapHomotopyCategoryFactors_hom_app, mapHomotopyCategoryFactors_inv_app, Category.id_comp]
    rw [CategoryTheory.Functor.map_id]
    -- The remaining identities are those of objects that agree only up to unfolding.
    symm
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))
  -- The quotient functor is essentially surjective, so it suffices to check on complexes.
  have : NatTrans.CommShift (whiskerLeft (HomotopyCategory.quotient V (.up ℤ))
      (mapHomotopyCategoryCompIso e (.up ℤ)).hom) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient V (.up ℤ))

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {ι : Type*} {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
  {F G : V ⥤ W} [F.Additive] [G.Additive]

/-- On the class of a complex `K`, the transformation induced by `τ : F ⟶ G` on homotopy
categories is the class of `τ` applied termwise to `K`. -/
lemma mapHomotopyCategory_app_quotient_obj (τ : F ⟶ G) {c : ComplexShape ι}
    (K : HomologicalComplex V c) :
    (NatTrans.mapHomotopyCategory τ c).app ((HomotopyCategory.quotient V c).obj K) =
      (HomotopyCategory.quotient W c).map ((τ.mapHomologicalComplex c).app K) :=
  Quotient.natTransLift_app _ _ _ _ K

/-- The transformation induced by `τ : F ⟶ G` on homotopy categories of cochain complexes
indexed by `ℤ` commutes with the shifts. -/
instance mapHomotopyCategory_commShift (τ : F ⟶ G) :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory τ (.up ℤ)) ℤ := by
  have h : Functor.whiskerLeft (HomotopyCategory.quotient V (.up ℤ))
      (NatTrans.mapHomotopyCategory τ (.up ℤ)) =
      (F.mapHomotopyCategoryFactors _).hom ≫
        Functor.whiskerRight (τ.mapHomologicalComplex (.up ℤ)) _ ≫
        (G.mapHomotopyCategoryFactors _).inv := by
    ext K
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      mapHomotopyCategory_app_quotient_obj, Functor.mapHomotopyCategoryFactors_hom_app,
      Functor.mapHomotopyCategoryFactors_inv_app, Category.id_comp]
    -- The identity is that of `G.mapHomotopyCategory` applied to the class of `K`.
    exact (Category.comp_id _).symm
  -- The quotient functor is essentially surjective, so it suffices to check on complexes.
  have : NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient V (.up ℤ))
      (NatTrans.mapHomotopyCategory τ (.up ℤ))) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft (HomotopyCategory.quotient V (.up ℤ))

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {ι : Type*} {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
  {F G : V ⥤ W} [F.Additive] [G.Additive]

/-- The forward transformation of the isomorphism induced by `e : F ≅ G` on homotopy categories
is the transformation induced by `e.hom`. -/
lemma mapHomotopyCategory_hom (e : F ≅ G) (c : ComplexShape ι) :
    (NatIso.mapHomotopyCategory e c).hom = NatTrans.mapHomotopyCategory e.hom c :=
  rfl

end CategoryTheory.NatIso
