/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.CategoryTheory.Sites.Monoidal
public import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# Exactness and additivity of the tensor product of sheaves

Let `A` be a monoidal category and `J` a Grothendieck topology such that sheafification of
`A`-valued presheaves is compatible with tensor products, so that `Sheaf J A` is monoidal with the
sheafified sectionwise tensor product (`CategoryTheory.Sheaf.monoidalCategory`). This file
transfers three properties of the tensor product of `A` to sheaves:

* if tensoring in `A` commutes with colimits of a given shape, so does tensoring in `Sheaf J A`;
* the sheafification of a presheaf whose sections are flat, in the sense that tensoring with them
  preserves finite limits, is a flat sheaf;
* if the tensor product of `A` is additive or linear in each variable, so is that of `Sheaf J A`.

No points of the site and no internal Hom are used, so the site may be large.

## Main declarations

* `CategoryTheory.Sheaf.tensorLeftSheafificationIso`: tensoring with the sheafification of a
  presheaf `P` is the sheafified sectionwise tensor product with `P`.
* `CategoryTheory.Sheaf.preservesColimitsOfShape_tensorLeft`,
  `CategoryTheory.Sheaf.preservesColimitsOfShape_tensorRight`.
* `CategoryTheory.Sheaf.preservesFiniteLimits_tensorLeft_presheafToSheaf_obj`.
* `CategoryTheory.Sheaf.monoidalPreadditive`, `CategoryTheory.Sheaf.monoidalLinear`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Sheaf

attribute [local instance] monoidalCategory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
  [MonoidalCategory A]

section Sheafification

variable [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]

/-- Tensoring a sheaf on the left with the sheafification of a presheaf `P` is the sheafification
of the sectionwise tensor product with `P`. -/
noncomputable def tensorLeftSheafificationIso (P : Cᵒᵖ ⥤ A) :
    tensorLeft ((presheafToSheaf J A).obj P) ≅
      sheafToPresheaf J A ⋙ tensorLeft P ⋙ presheafToSheaf J A :=
  Functor.isoWhiskerRight (sheafificationNatIso J A) (tensorLeft ((presheafToSheaf J A).obj P)) ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J A)
      (Functor.Monoidal.commTensorLeft (presheafToSheaf J A) P)

@[simp]
lemma tensorLeftSheafificationIso_hom_app (P : Cᵒᵖ ⥤ A) (F : Sheaf J A) :
    (tensorLeftSheafificationIso P).hom.app F =
      (presheafToSheaf J A).obj P ◁ (sheafificationIso F).hom ≫
        Functor.LaxMonoidal.μ (presheafToSheaf J A) P F.obj := by
  simp [tensorLeftSheafificationIso, sheafificationNatIso]

@[simp]
lemma tensorLeftSheafificationIso_inv_app (P : Cᵒᵖ ⥤ A) (F : Sheaf J A) :
    (tensorLeftSheafificationIso P).inv.app F =
      Functor.OplaxMonoidal.δ (presheafToSheaf J A) P F.obj ≫
        (presheafToSheaf J A).obj P ◁ (sheafificationIso F).inv := by
  simp [tensorLeftSheafificationIso, sheafificationNatIso]

section Colimits

variable {K : Type*} [Category* K] [HasColimitsOfShape K A]

variable [∀ X : A, PreservesColimitsOfShape K (tensorLeft X)] in
/-- Tensoring on the left with a sheaf commutes with the colimits with which tensoring on the left
commutes in the coefficient category. -/
instance preservesColimitsOfShape_tensorLeft (F : Sheaf J A) :
    PreservesColimitsOfShape K (tensorLeft F) := by
  have : PreservesColimitsOfShape K (tensorLeft ((presheafToSheaf J A).obj F.obj)) :=
    have := preservesColimitsOfShape_of_natIso (J := K)
      (Functor.Monoidal.commTensorLeft (presheafToSheaf J A) F.obj).symm
    preservesColimitsOfShape_of_presheafToSheaf_comp _
  exact preservesColimitsOfShape_of_natIso
    ((curriedTensor (Sheaf J A)).mapIso (sheafificationIso F).symm)

variable [∀ X : A, PreservesColimitsOfShape K (tensorRight X)] in
/-- Tensoring on the right with a sheaf commutes with the colimits with which tensoring on the
right commutes in the coefficient category. -/
instance preservesColimitsOfShape_tensorRight (F : Sheaf J A) :
    PreservesColimitsOfShape K (tensorRight F) := by
  have : PreservesColimitsOfShape K (tensorRight ((presheafToSheaf J A).obj F.obj)) :=
    have := preservesColimitsOfShape_of_natIso (J := K)
      (Functor.Monoidal.commTensorRight (presheafToSheaf J A) F.obj).symm
    preservesColimitsOfShape_of_presheafToSheaf_comp _
  exact preservesColimitsOfShape_of_natIso
    ((tensoringRight (Sheaf J A)).mapIso (sheafificationIso F).symm)

end Colimits

/-- Tensoring on the left with a sheaf is right exact when tensoring on the left in the coefficient
category is. -/
instance preservesFiniteColimits_tensorLeft [HasFiniteColimits A]
    [∀ X : A, PreservesFiniteColimits (tensorLeft X)] (F : Sheaf J A) :
    PreservesFiniteColimits (tensorLeft F) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- Tensoring on the right with a sheaf is right exact when tensoring on the right in the
coefficient category is. -/
instance preservesFiniteColimits_tensorRight [HasFiniteColimits A]
    [∀ X : A, PreservesFiniteColimits (tensorRight X)] (F : Sheaf J A) :
    PreservesFiniteColimits (tensorRight F) where
  preservesFiniteColimits _ _ _ := inferInstance

end Sheafification

/-- **Sheafifications of sectionwise flat presheaves are flat.** If tensoring with every object of
sections of a presheaf `P` preserves finite limits, then so does tensoring with the sheafification
of `P`. -/
theorem preservesFiniteLimits_tensorLeft_presheafToSheaf_obj [HasFiniteLimits A] [HasSheafify J A]
    [(J.W (A := A)).IsMonoidal] (P : Cᵒᵖ ⥤ A)
    [∀ U, PreservesFiniteLimits (tensorLeft (P.obj U))] :
    PreservesFiniteLimits (tensorLeft ((presheafToSheaf J A).obj P)) := by
  have : PreservesFiniteLimits (tensorLeft P) := ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteLimits_of_natIso (tensorLeftSheafificationIso P).symm

section Additive

variable [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]

/-- Whiskering a morphism of sheaves on the left is determined on sections by whiskering there. -/
@[reassoc]
lemma toTensorObj_comp_whiskerLeft_hom (F : Sheaf J A) {G G' : Sheaf J A} (g : G ⟶ G') :
    toTensorObj F G ≫ (F ◁ g).hom = (F.obj ◁ g.hom) ≫ toTensorObj F G' := by
  simpa using (toTensorObj_naturality (𝟙 F) g).symm

/-- Whiskering a morphism of sheaves on the right is determined on sections by whiskering
there. -/
@[reassoc]
lemma toTensorObj_comp_whiskerRight_hom {F F' : Sheaf J A} (f : F ⟶ F') (G : Sheaf J A) :
    toTensorObj F G ≫ (f ▷ G).hom = (f.hom ▷ G.obj) ≫ toTensorObj F' G := by
  simpa using (toTensorObj_naturality f (𝟙 G)).symm

variable [Preadditive A] [MonoidalPreadditive A]

/-- The tensor product of sheaves is additive in each variable when that of the coefficient
category is. -/
instance monoidalPreadditive : MonoidalPreadditive (Sheaf J A) where
  whiskerLeft_zero := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerLeft_hom]
    ext U
    simp
  zero_whiskerRight := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerRight_hom]
    ext U
    simp
  whiskerLeft_add f g := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerLeft_hom, Hom.add_hom, Hom.add_hom, Preadditive.comp_add,
      toTensorObj_comp_whiskerLeft_hom, toTensorObj_comp_whiskerLeft_hom]
    ext U
    simp
  add_whiskerRight f g := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerRight_hom, Hom.add_hom, Hom.add_hom, Preadditive.comp_add,
      toTensorObj_comp_whiskerRight_hom, toTensorObj_comp_whiskerRight_hom]
    ext U
    simp

variable (R : Type*) [Semiring R] [Linear R A] [MonoidalLinear R A]

/-- The tensor product of sheaves is linear in each variable when that of the coefficient
category is. -/
instance monoidalLinear : MonoidalLinear R (Sheaf J A) where
  whiskerLeft_smul F _ _ r f := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerLeft_hom, Hom.smul_hom, Hom.smul_hom, Linear.comp_smul,
      toTensorObj_comp_whiskerLeft_hom]
    ext U
    simp
  smul_whiskerRight r _ _ f F := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerRight_hom, Hom.smul_hom, Hom.smul_hom, Linear.comp_smul,
      toTensorObj_comp_whiskerRight_hom]
    ext U
    simp

end Additive

end CategoryTheory.Sheaf
