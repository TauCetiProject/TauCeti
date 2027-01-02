/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Basic

/-!
# Transport of tensors along a monoidal pseudofunctor

For monoidal pseudofunctors with strong monoidal transitions, `pushHom_η_comp_ε` shows
that the unit comparisons agree under transport to a later stage.
The tensorators identify the tensor of two transported objects with the transport of
their tensor. Under these identifications, `pushHom` preserves the tensor of two arrows.

The tensor formula is the covariant counterpart of
`CategoryTheory.Pseudofunctor.pullHom_δ_comp_tensorHom_comp_μ` in
`TauCeti.CategoryTheory.Sites.Descent.Monoidal`. The contravariant counterpart of
`pushHom_η_comp_ε` is `CategoryTheory.Pseudofunctor.pullHom_η_comp_ε` in the same module.
-/

public section

universe v' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  {i j k l : J} {a : i ⟶ k} {b : j ⟶ k}
  {X X' : F.obj (.mk i)} {Y Y' : F.obj (.mk j)}

/-- Transport along a common refinement preserves the comparison of the two unit objects. -/
@[simp]
lemma pushHom_η_comp_ε (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l)
    (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    pushHom (F := F) (η (F.map a.toLoc).toFunctor ≫ ε (F.map b.toLoc).toFunctor)
      c ac bc ha hb = η (F.map ac.toLoc).toFunctor ≫ ε (F.map bc.toLoc).toFunctor := by
  simp only [pushHom_eq, compIso_hom, compIso_inv, Functor.map_comp, Category.assoc]
  rw [mapComp'_hom_app_tensorUnit_comp_map_η_assoc, map_ε_comp_mapComp'_inv_app, ε_η_assoc]

/-- Transport commutes with the tensor of arrows conjugated by the transition tensorators. -/
@[simp]
lemma pushHom_δ_comp_tensorHom_comp_μ
    (φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y)
    (ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y')
    (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    pushHom (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
        μ (F.map b.toLoc).toFunctor Y Y') c ac bc ha hb =
      δ (F.map ac.toLoc).toFunctor X X' ≫
        (pushHom φ c ac bc ha hb ⊗ₘ pushHom ψ c ac bc ha hb) ≫
        μ (F.map bc.toLoc).toFunctor Y Y' := by
  simp only [pushHom_eq, compIso_hom, compIso_inv, Functor.map_comp, Category.assoc]
  rw [mapComp'_hom_app_tensor_comp_map_δ_assoc, map_μ_comp_mapComp'_inv_app, ← μ_natural_assoc,
    μ_δ_assoc]
  simp only [tensorHom_comp_tensorHom_assoc]

end CategoryTheory.Pseudofunctor
