/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Co
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pseudofunctors on 2-cell duals

A pseudofunctor induces a pseudofunctor between the 2-cell duals of its source and target.
Its local functors are the opposite local functors. The identity and composition comparisons
are inverted before taking opposites, as are the coherence maps of a 2-cell dual.

In particular, this construction lets path evaluation act on reversed 2-cells, while retaining
its full compatibility with whiskering and bicategory coherence.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: duals of 2-categories.
* Mathlib's pseudofunctors, by Yuma Mizuno and Calle Sönne.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pseudofunctor

open Bicategory Opposite TauCeti.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Apply a pseudofunctor to the 2-cell duals. The comparisons are the opposites of the
inverse comparisons of the original pseudofunctor. Its object and arrow maps are exposed
because they index the mapped 2-cells. -/
@[expose]
def co (F : B ⥤ᵖ C) : Co B ⥤ᵖ Co C where
  obj a := Co.co (F.obj a.unco)
  map f := op (F.map (unop f))
  map₂ η := (F.map₂ η.unop).op
  map₂_id f := Quiver.Hom.unop_inj (F.map₂_id (unop f))
  map₂_comp η θ := Quiver.Hom.unop_inj (F.map₂_comp θ.unop η.unop)
  mapId a := (F.mapId a.unco).symm.op
  mapComp f g := (F.mapComp (unop f) (unop g)).symm.op
  map₂_whisker_left f g h η := by
    apply Quiver.Hom.unop_inj
    -- Compute the opposite hom-category operations: composition reverses its factors.
    change F.map₂ (unop f ◁ η.unop) =
      ((F.mapComp (unop f) (unop h)).hom ≫ F.map (unop f) ◁ F.map₂ η.unop) ≫
        (F.mapComp (unop f) (unop g)).inv
    simpa only [Category.assoc] using F.map₂_whisker_left (unop f) η.unop
  map₂_whisker_right η h := by
    apply Quiver.Hom.unop_inj
    -- As above, compute the reversed composition in the opposite hom-category.
    change F.map₂ (η.unop ▷ unop h) =
      ((F.mapComp _ (unop h)).hom ≫ F.map₂ η.unop ▷ F.map (unop h)) ≫
        (F.mapComp _ (unop h)).inv
    simpa only [Category.assoc] using F.map₂_whisker_right η.unop (unop h)
  map₂_associator f g h := by
    apply Quiver.Hom.unop_inj
    -- Coherence in the dual is inverse coherence; unfold only the opposite operations.
    change F.map₂ (α_ (unop f) (unop g) (unop h)).inv =
      ((((F.mapComp _ _).hom ≫ F.map (unop f) ◁ (F.mapComp _ _).hom) ≫
        (α_ (F.map (unop f)) (F.map (unop g)) (F.map (unop h))).inv) ≫
          (F.mapComp _ _).inv ▷ F.map (unop h)) ≫ (F.mapComp _ _).inv
    simpa only [PrelaxFunctor.map₂_iso_inv, IsIso.inv_comp, IsIso.Iso.inv_hom,
      IsIso.Iso.inv_inv, inv_whiskerLeft, inv_whiskerRight, Category.assoc] using
      IsIso.inv_eq_inv.mpr (F.map₂_associator (unop f) (unop g) (unop h))
  map₂_left_unitor f := by
    apply Quiver.Hom.unop_inj
    -- The dual left unitor is the reversed inverse of the original left unitor.
    change F.map₂ (λ_ (unop f)).inv =
      ((λ_ (F.map (unop f))).inv ≫ (F.mapId _).inv ▷ F.map (unop f)) ≫
        (F.mapComp _ _).inv
    simpa only [toLax, Category.assoc] using F.toLax.map₂_leftUnitor (unop f)
  map₂_right_unitor f := by
    apply Quiver.Hom.unop_inj
    -- The dual right unitor is the reversed inverse of the original right unitor.
    change F.map₂ (ρ_ (unop f)).inv =
      ((ρ_ (F.map (unop f))).inv ≫ F.map (unop f) ◁ (F.mapId _).inv) ≫
        (F.mapComp _ _).inv
    simpa only [toLax, Category.assoc] using F.toLax.map₂_rightUnitor (unop f)

@[simp]
theorem co_obj (F : B ⥤ᵖ C) (a : Co B) : F.co.obj a = Co.co (F.obj a.unco) := (rfl)

@[simp]
theorem co_map (F : B ⥤ᵖ C) {a b : Co B} (f : a ⟶ b) :
    F.co.map f = op (F.map (unop f)) := (rfl)

@[simp]
theorem co_map₂ (F : B ⥤ᵖ C) {a b : Co B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.co.map₂ η = (F.map₂ η.unop).op := (rfl)

@[simp]
theorem co_mapId (F : B ⥤ᵖ C) (a : Co B) :
    F.co.mapId a = (F.mapId a.unco).symm.op := (rfl)

@[simp]
theorem co_mapComp (F : B ⥤ᵖ C) {a b c : Co B} (f : a ⟶ b) (g : b ⟶ c) :
    F.co.mapComp f g = (F.mapComp (unop f) (unop g)).symm.op := (rfl)

/-- On each hom-category, dualization takes the opposite of the original local functor. -/
@[simp]
theorem co_mapFunctor (F : B ⥤ᵖ C) (a b : Co B) :
    F.co.mapFunctor a b = (F.mapFunctor a.unco b.unco).op := (rfl)

/-- Dualizing the identity pseudofunctor gives the identity on the 2-cell dual. -/
@[simp]
theorem co_id : (Pseudofunctor.id B).co = Pseudofunctor.id (Co B) := by
  dsimp only [co, Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id]
  rfl

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Dualization preserves composition, including both comparison isomorphisms. -/
@[simp]
theorem co_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) :
    (F.comp G).co = F.co.comp G.co := by
  dsimp only [co, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
  congr 1

end CategoryTheory.Pseudofunctor
