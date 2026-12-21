/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Transporting interpretations of tensor words along isomorphisms

Mathlib's `CategoryTheory.FreeMonoidalCategory.projectObj f` interprets a formal tensor word in
the generators `C` as an object of a monoidal category `D`, once the generators are interpreted
by `f : C → D`. This file transports such interpretations along isomorphisms: a family of
isomorphisms `e a : f a ≅ g a` extends to isomorphisms
`FreeMonoidalCategory.projectObjIso e X : projectObj f X ≅ projectObj g X` for every word `X`,
the unit word going to the identity and a tensor word to the tensor product of isomorphisms.
The extension is compatible with identities, composites and inverses of the families.

A strong monoidal functor `F : D ⥤ E` commutes with these interpretations up to the comparison
`FreeMonoidalCategory.projectObjMapIso F f X : F.obj (projectObj f X) ≅ projectObj (F.obj ∘ f) X`,
built from the tensorators and the unit comparison of `F`. The comparison is natural in the
interpretation of the generators, is the identity for the identity functor, and is compatible
with composites of functors.

These isomorphisms are the objectwise data of morphisms between interpretations of a tensor
signature, which are families of isomorphisms of generators compatible with the generating
morphisms after extension to their source and target words.
-/

public section

universe u u' v' u'' v'' u''' v'''

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory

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

section Map

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal]

/-- The comparison between the image under a strong monoidal functor `F` of the interpretation of
a tensor word and the interpretation of the word on the images of the generators, built from the
tensorators and the unit comparison of `F`. -/
@[expose] def projectObjMapIso (f : C → D) :
    ∀ X : FreeMonoidalCategory C, F.obj (projectObj f X) ≅ projectObj (fun a ↦ F.obj (f a)) X
  | .of _ => Iso.refl _
  | .unit => (Functor.Monoidal.εIso F).symm
  | .tensor X Y => (Functor.Monoidal.μIso F _ _).symm ≪≫
      (projectObjMapIso f X ⊗ᵢ projectObjMapIso f Y)

variable (f : C → D)

@[simp]
theorem projectObjMapIso_of (a : C) : projectObjMapIso F f (.of a) = Iso.refl (F.obj (f a)) :=
  (rfl)

@[simp]
theorem projectObjMapIso_tensorUnit_hom :
    (projectObjMapIso F f (𝟙_ (FreeMonoidalCategory C))).hom = η F :=
  (rfl)

@[simp]
theorem projectObjMapIso_tensorUnit_inv :
    (projectObjMapIso F f (𝟙_ (FreeMonoidalCategory C))).inv = ε F :=
  (rfl)

@[simp]
theorem projectObjMapIso_tensor_hom (X Y : FreeMonoidalCategory C) :
    (projectObjMapIso F f (X ⊗ Y)).hom =
      δ F (projectObj f X) (projectObj f Y) ≫
        ((projectObjMapIso F f X).hom ⊗ₘ (projectObjMapIso F f Y).hom) :=
  (rfl)

@[simp]
theorem projectObjMapIso_tensor_inv (X Y : FreeMonoidalCategory C) :
    (projectObjMapIso F f (X ⊗ Y)).inv =
      ((projectObjMapIso F f X).inv ⊗ₘ (projectObjMapIso F f Y).inv) ≫
        μ F (projectObj f X) (projectObj f Y) :=
  (rfl)

variable {f} in
/-- The comparison `projectObjMapIso` is natural in the interpretation of the generators. -/
@[reassoc]
theorem map_projectObjIso_hom_comp_projectObjMapIso_hom (e : ∀ a, f a ≅ g a)
    (X : FreeMonoidalCategory C) :
    F.map (projectObjIso e X).hom ≫ (projectObjMapIso F g X).hom =
      (projectObjMapIso F f X).hom ≫ (projectObjIso (fun a ↦ F.mapIso (e a)) X).hom := by
  -- The comparisons and the isomorphisms are typed at `projectObj _ X`, which is a tensor product
  -- or the unit only after unfolding `projectObj`, so `simp` cannot cancel the identities.
  induction X with
  | of a => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | unit => exact (((congrArg (· ≫ η F) (F.map_id _)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm)
  | tensor X Y hX hY =>
    change F.map ((projectObjIso e X).hom ⊗ₘ (projectObjIso e Y).hom) ≫
        δ F (projectObj g X) (projectObj g Y) ≫
          ((projectObjMapIso F g X).hom ⊗ₘ (projectObjMapIso F g Y).hom) =
      (δ F (projectObj f X) (projectObj f Y) ≫
        ((projectObjMapIso F f X).hom ⊗ₘ (projectObjMapIso F f Y).hom)) ≫
          ((projectObjIso (fun a ↦ F.mapIso (e a)) X).hom ⊗ₘ
            (projectObjIso (fun a ↦ F.mapIso (e a)) Y).hom)
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom, hX, hY, Category.assoc,
      tensorHom_comp_tensorHom]

/-- For the identity functor, the comparison `projectObjMapIso` is the identity. -/
@[simp]
theorem projectObjMapIso_id (X : FreeMonoidalCategory C) :
    projectObjMapIso (𝟭 D) f X = Iso.refl (projectObj f X) := by
  ext
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y hX hY =>
    refine (projectObjMapIso_tensor_hom (𝟭 D) f X Y).trans ?_
    rw [hX, hY, Iso.refl_hom, Iso.refl_hom]
    exact (Category.id_comp _).trans (id_tensorHom_id _ _)

/-- For a composite of strong monoidal functors, the comparison `projectObjMapIso` is the image of
the comparison of the first functor followed by the comparison of the second. -/
theorem projectObjMapIso_comp {E' : Type u'''} [Category.{v'''} E'] [MonoidalCategory E']
    (G : E ⥤ E') [G.Monoidal] (X : FreeMonoidalCategory C) :
    projectObjMapIso (F ⋙ G) f X =
      G.mapIso (projectObjMapIso F f X) ≪≫ projectObjMapIso G (fun a ↦ F.obj (f a)) X := by
  ext
  induction X with
  | of a => exact ((Category.comp_id _).trans (G.map_id _)).symm
  | unit => rfl
  | tensor X Y hX hY =>
    change (G.map (δ F (projectObj f X) (projectObj f Y)) ≫ δ G _ _) ≫
        ((projectObjMapIso (F ⋙ G) f X).hom ⊗ₘ (projectObjMapIso (F ⋙ G) f Y).hom) =
      G.map (δ F (projectObj f X) (projectObj f Y) ≫
        ((projectObjMapIso F f X).hom ⊗ₘ (projectObjMapIso F f Y).hom)) ≫
          δ G _ _ ≫ ((projectObjMapIso G (fun a ↦ F.obj (f a)) X).hom ⊗ₘ
            (projectObjMapIso G (fun a ↦ F.obj (f a)) Y).hom)
    rw [hX, hY, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
      Functor.mapIso_hom, ← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc,
      Category.assoc, δ_natural_assoc]

end Map

end CategoryTheory.FreeMonoidalCategory
