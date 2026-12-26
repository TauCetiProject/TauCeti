/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.ProjectObj
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# Flattening formal tensor expressions

Reading generators from left to right erases parentheses and units. The isomorphism
`projectObjIsoListTensor` compares the interpretation of the formal expression with the
ordered tensor product of its flattened word. It is natural in the interpretation of the
generators, and on an expression which is already a right-associated product of generators it is
an equality transport.
-/

public section

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory TauCeti

variable {C D : Type*} [Category* D] [MonoidalCategory D] {f g : C → D}

/-- Read the generators of a formal tensor expression from left to right, erasing units. -/
@[expose]
def word : FreeMonoidalCategory C → List C
  | .of a => [a]
  | .unit => []
  | .tensor X Y => word X ++ word Y

@[simp]
theorem word_of (a : C) : (of a).word = [a] := (rfl)

@[simp]
theorem word_tensorUnit : (𝟙_ (FreeMonoidalCategory C)).word = [] := (rfl)

@[simp]
theorem word_tensor (X Y : FreeMonoidalCategory C) : (X ⊗ Y).word = X.word ++ Y.word := (rfl)

/-- Flattening after substituting tensor expressions concatenates their words in order. -/
@[simp]
theorem word_projectObj {C' : Type*} (h : C → FreeMonoidalCategory C')
    (X : FreeMonoidalCategory C) :
    (projectObj h X).word = X.word.flatMap (fun a ↦ (h a).word) := by
  induction X with
  | of a => exact (List.append_nil _).symm
  | unit => rfl
  | tensor X Y ihX ihY =>
    -- Expose the tensor in the target of the object interpretation.
    change (projectObj h X ⊗ projectObj h Y).word = (X ⊗ Y).word.flatMap _
    rw [word_tensor, word_tensor, List.flatMap_append, ihX, ihY]

/-- The canonical isomorphism from the parenthesized interpretation of a tensor expression
to the right-associated tensor product of its generators. -/
def projectObjIsoListTensor (f : C → D) :
    ∀ X : FreeMonoidalCategory C, projectObj f X ≅ listTensor f X.word
  | .of a => (ρ_ (f a)).symm
  | .unit => Iso.refl _
  | .tensor X Y => (projectObjIsoListTensor f X ⊗ᵢ projectObjIsoListTensor f Y) ≪≫
      (listTensorAppendIso f X.word Y.word).symm

@[simp]
theorem projectObjIsoListTensor_of (f : C → D) (a : C) :
    projectObjIsoListTensor f (.of a) = (ρ_ (f a)).symm := (rfl)

@[simp]
theorem projectObjIsoListTensor_tensorUnit (f : C → D) :
    projectObjIsoListTensor f (𝟙_ (FreeMonoidalCategory C)) = Iso.refl (𝟙_ D) := (rfl)

/-- The tensor comparison normalizes its factors and then concatenates their words. -/
@[simp]
theorem projectObjIsoListTensor_tensor (f : C → D) (X Y : FreeMonoidalCategory C) :
    projectObjIsoListTensor f (X ⊗ Y) =
      (projectObjIsoListTensor f X ⊗ᵢ projectObjIsoListTensor f Y) ≪≫
        (listTensorAppendIso f X.word Y.word).symm := (rfl)

/-- Flattening the interpreted expression commutes with changing the generator interpretations
by isomorphisms. -/
@[reassoc]
theorem projectObjIsoListTensor_hom_naturality (e : ∀ a, f a ≅ g a)
    (X : FreeMonoidalCategory C) :
    (projectObjIso e X).hom ≫ (projectObjIsoListTensor g X).hom =
      (projectObjIsoListTensor f X).hom ≫ (listTensorMapIso e X.word).hom := by
  induction X with
  | of a =>
    -- Make the singleton word explicit in the target of the induction step.
    change (projectObjIso e (.of a)).hom ≫ (projectObjIsoListTensor g (.of a)).hom =
      _ ≫ (listTensorMapIso e [a]).hom
    simp only [projectObjIso_of, projectObjIsoListTensor_of, Iso.symm_hom, listTensor_cons,
      listTensor_nil, listTensorMapIso_cons, listTensorMapIso_nil, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, whiskerRight_id]
    exact (Iso.inv_hom_id_assoc _ _).symm
  | unit =>
    -- Use the monoidal unit notation of the computation lemmas.
    change (projectObjIso e (𝟙_ _)).hom ≫ (projectObjIsoListTensor g (𝟙_ _)).hom =
      (projectObjIsoListTensor f (𝟙_ _)).hom ≫ (listTensorMapIso e []).hom
    simp only [projectObjIso_tensorUnit, projectObjIsoListTensor_tensorUnit, listTensorMapIso_nil,
      Iso.refl_hom]
    rfl
  | tensor X Y ihX ihY =>
    -- Expose the tensor notation and the concatenated word for the computation lemmas.
    change (projectObjIso e (X ⊗ Y)).hom ≫ (projectObjIsoListTensor g (X ⊗ Y)).hom =
      (projectObjIsoListTensor f (X ⊗ Y)).hom ≫ (listTensorMapIso e (X.word ++ Y.word)).hom
    rw [projectObjIso_tensor, projectObjIsoListTensor_tensor, projectObjIsoListTensor_tensor]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    -- Expose the interpreted tensor so the compositions have the same intermediate objects.
    dsimp only [projectObj, word, tensorObj]
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, ihX, ihY,
      ← tensorHom_comp_tensorHom_assoc]
    simp only [listTensorMapIso_hom]
    congr 1
    apply ((listTensorAppendIso f X.word Y.word).eq_inv_comp).mpr
    rw [← Category.assoc, (listTensorAppendIso g X.word Y.word).comp_inv_eq]
    exact (listTensorAppendIso_hom_naturality (fun i ↦ (e i).hom) X.word Y.word).symm

/-! ### Expressions which are already right-associated -/

/-- The word of a right-associated tensor product of formal expressions is the concatenation of
their words. -/
@[simp]
theorem word_listTensor {C' : Type*} (h : C' → FreeMonoidalCategory C) (l : List C') :
    (listTensor h l).word = l.flatMap (fun a ↦ (h a).word) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [listTensor_cons, word_tensor, ih, List.flatMap_cons]

/-- The word of the right-associated tensor product of a list of generators is that list. -/
theorem word_listTensor_of (l : List C) : (listTensor of l).word = l := by simp

/-- Interpreting a right-associated tensor product of formal expressions gives the
right-associated tensor product of their interpretations. -/
@[simp]
theorem projectObj_listTensor {C' : Type*} (f : C → D) (h : C' → FreeMonoidalCategory C)
    (l : List C') :
    projectObj f (listTensor h l) = listTensor (fun a ↦ projectObj f (h a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (projectObj f (h a) ⊗ ·) ih

/-- Interpreting the right-associated tensor product of a list of generators gives the ordered
tensor product of their interpretations. -/
theorem projectObj_listTensor_of (f : C → D) (l : List C) :
    projectObj f (listTensor of l) = listTensor f l :=
  projectObj_listTensor f of l

/-- On the right-associated tensor product of a list of generators, the flattening comparison is
transport along the equality of the two interpretations. -/
theorem projectObjIsoListTensor_listTensor_of (f : C → D) (l : List C) :
    projectObjIsoListTensor f (listTensor of l) =
      eqToIso ((projectObj_listTensor_of f l).trans
        (congrArg (listTensor f) (word_listTensor_of l).symm)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have key (m : List C) (Z : D) (hZ : Z = listTensor f m) :
        ((ρ_ (f a)).symm ⊗ᵢ eqToIso hZ) ≪≫ (listTensorAppendIso f [a] m).symm =
          eqToIso (congrArg (f a ⊗ ·) hZ) := by
      subst hZ
      ext
      simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Iso.symm_hom, eqToHom_refl,
        tensorHom_id, listTensorAppendIso_cons, listTensorAppendIso_nil, Iso.trans_inv,
        whiskerLeftIso_inv, Iso.symm_inv]
      monoidal
    -- A cons is the tensor product of its head and its tail.
    have hcons : projectObjIsoListTensor f (listTensor of (a :: l)) =
        ((ρ_ (f a)).symm ⊗ᵢ projectObjIsoListTensor f (listTensor of l)) ≪≫
          (listTensorAppendIso f [a] (listTensor of l).word).symm :=
      projectObjIsoListTensor_tensor f (of a) (listTensor of l)
    rw [hcons, ih]
    exact key _ _ _

end CategoryTheory.FreeMonoidalCategory
