/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Linear
public import TauCeti.CategoryTheory.Sites.Monoidal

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
    NatIso.ofComponents (fun F ↦ Functor.Monoidal.μIso (presheafToSheaf J A) P F.obj)
      fun f ↦ by simp

/-- The presheaf tensor product followed by sheafification is sheafification followed by the
tensor product with the sheafified left factor. -/
noncomputable def presheafToSheafCompTensorLeftIso (P : Cᵒᵖ ⥤ A) :
    presheafToSheaf J A ⋙ tensorLeft ((presheafToSheaf J A).obj P) ≅
      tensorLeft P ⋙ presheafToSheaf J A :=
  NatIso.ofComponents (fun Q ↦ Functor.Monoidal.μIso (presheafToSheaf J A) P Q) fun f ↦ by simp

/-- The presheaf tensor product followed by sheafification is sheafification followed by the
tensor product with the sheafified right factor. -/
noncomputable def presheafToSheafCompTensorRightIso (P : Cᵒᵖ ⥤ A) :
    presheafToSheaf J A ⋙ tensorRight ((presheafToSheaf J A).obj P) ≅
      tensorRight P ⋙ presheafToSheaf J A :=
  NatIso.ofComponents (fun Q ↦ Functor.Monoidal.μIso (presheafToSheaf J A) Q P) fun f ↦ by simp

section Colimits

variable {K : Type*} [Category* K] [HasColimitsOfShape K A]

omit [MonoidalCategory A] [(J.W (A := A)).IsMonoidal] in
/-- A functor out of a category of sheaves commutes with colimits of a given shape as soon as its
composite with sheafification does. -/
theorem preservesColimitsOfShape_of_presheafToSheaf_comp {B : Type*} [Category* B]
    (T : Sheaf J A ⥤ B) [PreservesColimitsOfShape K (presheafToSheaf J A ⋙ T)] :
    PreservesColimitsOfShape K T where
  preservesColimit {D} := by
    let e : (D ⋙ sheafToPresheaf J A) ⋙ presheafToSheaf J A ≅ D :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (sheafificationNatIso J A).symm ≪≫
        D.rightUnitor
    have h := colimit.isColimit (D ⋙ sheafToPresheaf J A)
    have : PreservesColimit ((D ⋙ sheafToPresheaf J A) ⋙ presheafToSheaf J A) T :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves (presheafToSheaf J A) h)
        (isColimitOfPreserves (presheafToSheaf J A ⋙ T) h)
    exact preservesColimit_of_iso_diagram T e

variable [∀ X : A, PreservesColimitsOfShape K (tensorLeft X)] in
/-- Tensoring on the left with a sheaf commutes with the colimits with which tensoring on the left
commutes in the coefficient category. -/
instance preservesColimitsOfShape_tensorLeft (F : Sheaf J A) :
    PreservesColimitsOfShape K (tensorLeft F) := by
  have : PreservesColimitsOfShape K (tensorLeft F.obj) :=
    preservesColimitsOfShape_of_evaluation _ _ fun U ↦
      inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation Cᵒᵖ A).obj U ⋙ tensorLeft (F.obj.obj U)))
  have : PreservesColimitsOfShape K (tensorLeft ((presheafToSheaf J A).obj F.obj)) :=
    have := preservesColimitsOfShape_of_natIso (J := K)
      (presheafToSheafCompTensorLeftIso (J := J) F.obj).symm
    preservesColimitsOfShape_of_presheafToSheaf_comp _
  exact preservesColimitsOfShape_of_natIso
    ((curriedTensor (Sheaf J A)).mapIso (sheafificationIso F).symm)

variable [∀ X : A, PreservesColimitsOfShape K (tensorRight X)] in
/-- Tensoring on the right with a sheaf commutes with the colimits with which tensoring on the
right commutes in the coefficient category. -/
instance preservesColimitsOfShape_tensorRight (F : Sheaf J A) :
    PreservesColimitsOfShape K (tensorRight F) := by
  have : PreservesColimitsOfShape K (tensorRight F.obj) :=
    preservesColimitsOfShape_of_evaluation _ _ fun U ↦
      inferInstanceAs (PreservesColimitsOfShape K
        ((evaluation Cᵒᵖ A).obj U ⋙ tensorRight (F.obj.obj U)))
  have : PreservesColimitsOfShape K (tensorRight ((presheafToSheaf J A).obj F.obj)) :=
    have := preservesColimitsOfShape_of_natIso (J := K)
      (presheafToSheafCompTensorRightIso (J := J) F.obj).symm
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
  have : PreservesFiniteLimits (tensorLeft P) :=
    ⟨fun K _ _ ↦ preservesLimitsOfShape_of_evaluation _ _ fun U ↦
      inferInstanceAs (PreservesLimitsOfShape K
        ((evaluation Cᵒᵖ A).obj U ⋙ tensorLeft (P.obj U)))⟩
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

omit [MonoidalCategory A] [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]
  [MonoidalPreadditive A] in
private lemma add_hom {F G : Sheaf J A} (f g : F ⟶ G) : (f + g).hom = f.hom + g.hom :=
  (sheafToPresheaf J A).map_add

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
    rw [toTensorObj_comp_whiskerLeft_hom, add_hom, add_hom, Preadditive.comp_add,
      toTensorObj_comp_whiskerLeft_hom, toTensorObj_comp_whiskerLeft_hom]
    ext U
    simp
  add_whiskerRight f g := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerRight_hom, add_hom, add_hom, Preadditive.comp_add,
      toTensorObj_comp_whiskerRight_hom, toTensorObj_comp_whiskerRight_hom]
    ext U
    simp

variable (R : Type*) [Semiring R] [Linear R A] [MonoidalLinear R A]

omit [MonoidalCategory A] [HasWeakSheafify J A] [(J.W (A := A)).IsMonoidal]
  [MonoidalPreadditive A] [MonoidalLinear R A] in
variable {R} in
private lemma smul_hom {F G : Sheaf J A} (r : R) (f : F ⟶ G) : (r • f).hom = r • f.hom :=
  (sheafToPresheaf J A).map_smul r f

/-- The tensor product of sheaves is linear in each variable when that of the coefficient
category is. -/
instance monoidalLinear : MonoidalLinear R (Sheaf J A) where
  whiskerLeft_smul F _ _ r f := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerLeft_hom, smul_hom, smul_hom, Linear.comp_smul,
      toTensorObj_comp_whiskerLeft_hom]
    ext U
    simp
  smul_whiskerRight r _ _ f F := tensorObj_hom_ext <| by
    rw [toTensorObj_comp_whiskerRight_hom, smul_hom, smul_hom, Linear.comp_smul,
      toTensorObj_comp_whiskerRight_hom]
    ext U
    simp

end Additive

end CategoryTheory.Sheaf
