/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Basic

/-!
# Transporting interpretations of tensor words along isomorphisms

Mathlib's `CategoryTheory.FreeMonoidalCategory.projectObj f` interprets a formal tensor word in
the generators `C` as an object of a monoidal category `D`, once the generators are interpreted
by `f : C → D`. This file transports such interpretations along isomorphisms: a family of
isomorphisms `e a : f a ≅ g a` extends to isomorphisms
`FreeMonoidalCategory.projectObjIso e X : projectObj f X ≅ projectObj g X` for every word `X`,
the unit word going to the identity and a tensor word to the tensor product of isomorphisms.
The extension is compatible with identities, composites and inverses of the families.

These isomorphisms are the objectwise data of morphisms between interpretations of a tensor
signature, which are families of isomorphisms of generators compatible with the generating
morphisms after extension to their source and target words.

Flattening the parentheses gives a list of generators. The isomorphism `projectObjIsoListTensor`
compares the parenthesized interpretation with the ordered tensor product of that list.
-/

public section

universe u u' v'

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory
open TauCeti

variable {C : Type u} {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {f g h : C → D}

/-- The isomorphism between the interpretations of a tensor word induced by isomorphisms
`e a : f a ≅ g a` of the interpretations of its generators. -/
def projectObjIso (e : ∀ a, f a ≅ g a) :
    ∀ X : FreeMonoidalCategory C, projectObj f X ≅ projectObj g X
  | .of a => e a
  | .unit => Iso.refl _
  | .tensor X Y => projectObjIso e X ⊗ᵢ projectObjIso e Y

@[simp]
theorem projectObjIso_of (e : ∀ a, f a ≅ g a) (a : C) : projectObjIso e (.of a) = e a :=
  (rfl)

@[simp]
theorem projectObjIso_tensorUnit (e : ∀ a, f a ≅ g a) :
    projectObjIso e (𝟙_ (FreeMonoidalCategory C)) = Iso.refl (𝟙_ D) :=
  (rfl)

@[simp]
theorem projectObjIso_tensor (e : ∀ a, f a ≅ g a) (X Y : FreeMonoidalCategory C) :
    projectObjIso e (X ⊗ Y) = projectObjIso e X ⊗ᵢ projectObjIso e Y :=
  (rfl)

@[simp]
theorem projectObjIso_refl (X : FreeMonoidalCategory C) :
    projectObjIso (fun a ↦ Iso.refl (f a)) X = Iso.refl (projectObj f X) := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y hX hY =>
    dsimp only [projectObjIso, projectObj]
    rw [hX, hY]
    ext
    simp

@[simp]
theorem projectObjIso_trans (e : ∀ a, f a ≅ g a) (e' : ∀ a, g a ≅ h a)
    (X : FreeMonoidalCategory C) :
    projectObjIso (fun a ↦ e a ≪≫ e' a) X = projectObjIso e X ≪≫ projectObjIso e' X := by
  induction X with
  | of a => rfl
  | unit => exact (Iso.refl_trans _).symm
  | tensor X Y hX hY =>
    dsimp only [projectObjIso, projectObj]
    rw [hX, hY]
    ext
    simp

@[simp]
theorem projectObjIso_symm (e : ∀ a, f a ≅ g a) (X : FreeMonoidalCategory C) :
    projectObjIso (fun a ↦ (e a).symm) X = (projectObjIso e X).symm := by
  induction X with
  | of a => rfl
  | unit => exact (Iso.refl_symm _).symm
  | tensor X Y hX hY =>
    dsimp only [projectObjIso, projectObj]
    rw [hX, hY]
    ext
    simp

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
theorem projectObjIsoListTensor_tensor (f : C → D) (X Y : FreeMonoidalCategory C) :
    projectObjIsoListTensor f (X ⊗ Y) =
      (projectObjIsoListTensor f X ⊗ᵢ projectObjIsoListTensor f Y) ≪≫
        (listTensorAppendIso f X.word Y.word).symm := (rfl)

end CategoryTheory.FreeMonoidalCategory
