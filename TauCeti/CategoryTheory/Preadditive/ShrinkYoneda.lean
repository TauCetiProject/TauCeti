/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Shrunk Hom groups in a locally small preadditive category

In a `w`-locally small preadditive category `𝒜`, every Hom group has a model in `Type w`.
Composing with such models gives the bifunctor
`TauCeti.shrinkPreadditiveCoyoneda : 𝒜ᵒᵖ ⥤ 𝒜 ⥤ AddCommGrpCat.{w}`, sending `(X, Y)` to the
group `Shrink.{w} (X ⟶ Y)`, with morphisms acting by pre- and postcomposition. The additive
equivalence `TauCeti.shrinkPreadditiveCoyonedaObjObjEquiv` identifies its values with the Hom
groups, and the bifunctor is additive in each variable. It is the additive counterpart of
Mathlib's `CategoryTheory.shrinkCoyoneda`, and it lets Hom groups of large categories, such as
categories of modules over an essentially small category, serve as values of modules.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe w v u

namespace TauCeti

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [LocallySmall.{w} 𝒜]

/-- The preadditive coYoneda bifunctor of a `w`-locally small preadditive category, with values
the `w`-small models `Shrink.{w} (X ⟶ Y)` of its Hom groups. -/
@[pp_with_univ]
def shrinkPreadditiveCoyoneda : 𝒜ᵒᵖ ⥤ 𝒜 ⥤ AddCommGrpCat.{w} where
  obj X :=
    { obj Y := AddCommGrpCat.of (Shrink.{w} (X.unop ⟶ Y))
      map g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x ↦ equivShrink _ ((equivShrink _).symm x ≫ g)) (by simp))
      map_id Y := by ext; simp
      map_comp f g := by ext; simp }
  map f :=
    { app Y := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x ↦ equivShrink _ (f.unop ≫ (equivShrink _).symm x)) (by simp))
      naturality Y Y' g := by ext; simp }
  map_id X := by ext; simp
  map_comp f g := by ext; simp

/-- The value of `shrinkPreadditiveCoyoneda` at `(X, Y)` is additively equivalent to the Hom
group `X.unop ⟶ Y`. -/
def shrinkPreadditiveCoyonedaObjObjEquiv {X : 𝒜ᵒᵖ} {Y : 𝒜} :
    (shrinkPreadditiveCoyoneda.{w}.obj X).obj Y ≃+ (X.unop ⟶ Y) :=
  Shrink.addEquiv

/-- Postcomposition in the shrunk Hom group. -/
@[simp]
theorem shrinkPreadditiveCoyonedaObjObjEquiv_obj_map (X : 𝒜ᵒᵖ) {Y Y' : 𝒜} (g : Y ⟶ Y')
    (x : (shrinkPreadditiveCoyoneda.{w}.obj X).obj Y) :
    shrinkPreadditiveCoyonedaObjObjEquiv (((shrinkPreadditiveCoyoneda.{w}.obj X).map g).hom x) =
      shrinkPreadditiveCoyonedaObjObjEquiv x ≫ g :=
  (equivShrink _).symm_apply_apply _

/-- Precomposition in the shrunk Hom group. -/
@[simp]
theorem shrinkPreadditiveCoyonedaObjObjEquiv_map_app {X X' : 𝒜ᵒᵖ} (f : X ⟶ X') (Y : 𝒜)
    (x : (shrinkPreadditiveCoyoneda.{w}.obj X).obj Y) :
    shrinkPreadditiveCoyonedaObjObjEquiv (((shrinkPreadditiveCoyoneda.{w}.map f).app Y).hom x) =
      f.unop ≫ shrinkPreadditiveCoyonedaObjObjEquiv x :=
  (equivShrink _).symm_apply_apply _

instance (X : 𝒜ᵒᵖ) : (shrinkPreadditiveCoyoneda.{w}.obj X).Additive where
  map_add {_ _ f g} := by
    ext x
    apply shrinkPreadditiveCoyonedaObjObjEquiv.injective
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, map_add,
      shrinkPreadditiveCoyonedaObjObjEquiv_obj_map, Preadditive.comp_add]

instance (Y : 𝒜) : ((shrinkPreadditiveCoyoneda.{w} (𝒜 := 𝒜)).flip.obj Y).Additive where
  map_add {_ _ f g} := by
    ext x
    -- After flipping, the values are typed through `flip`, so the simp lemma for
    -- precomposition does not match; unfold the precomposition maps directly.
    change equivShrink _ ((f + g).unop ≫ (equivShrink _).symm x) =
      equivShrink _ (f.unop ≫ (equivShrink _).symm x) +
        equivShrink _ (g.unop ≫ (equivShrink _).symm x)
    rw [unop_add, Preadditive.add_comp, equivShrink_add]

instance : (shrinkPreadditiveCoyoneda.{w} (𝒜 := 𝒜)).Additive where
  map_add {_ _ f g} := by
    ext Y : 2
    exact ((shrinkPreadditiveCoyoneda.{w} (𝒜 := 𝒜)).flip.obj Y).map_add

instance : (shrinkPreadditiveCoyoneda.{w} (𝒜 := 𝒜)).flip.Additive where
  map_add {_ _ f g} := by
    ext X : 2
    exact (shrinkPreadditiveCoyoneda.{w}.obj X).map_add

end TauCeti
