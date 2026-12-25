/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.End
public import TauCeti.CategoryTheory.Center.Decomposition
public import TauCeti.CategoryTheory.Monoidal.Functor.EndUnit

/-!
# The centre of a category with a monoidal action

Let `F : T ⥤ C ⥤ C` be a monoidal functor. The unit object of `C ⥤ C` is the identity functor, so
`F.mapEndUnit e` is an element of the centre of `C` for each `e : End (𝟙_ T)`. If `e` acts in the
same way on both sides of `N : T` (always true in a braided category), then the functor `F.obj N`
commutes with this central element. Hence `F.obj N` preserves the objects on which it acts as the
identity, and, for an idempotent, commutes with the projection to these objects.

## Main declarations

* `CategoryTheory.Functor.map_app_mapEndUnit`: `F.obj N` commutes with `F.mapEndUnit e`.
* `CategoryTheory.CatCenter.isIdentityOn.obj`: a functor that commutes with a central element `p`
  preserves the objects on which `p` acts as the identity.
* `CategoryTheory.CatCenter.imageFunctorCompIso`: a functor that commutes with a central idempotent
  commutes with the projection to its image.
-/

public section

namespace CategoryTheory

open MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

namespace Functor

variable {T C : Type*} [Category* T] [MonoidalCategory T] [Category* C]
  (F : T ⥤ C ⥤ C) [F.Monoidal]

/-- If `e` acts in the same way on both sides of `N`, then the functor `F.obj N` commutes with the
central element `F.mapEndUnit e`. -/
theorem map_app_mapEndUnit (e : End (𝟙_ T)) (N : T)
    (he : (ρ_ N).inv ≫ N ◁ e.asHom ≫ (ρ_ N).hom = (λ_ N).inv ≫ e.asHom ▷ N ≫ (λ_ N).hom)
    (X : C) :
    (F.obj N).map (CatCenter.app (F.mapEndUnit e) X) =
      CatCenter.app (F.mapEndUnit e) ((F.obj N).obj X) := by
  have h := (F.map_rightUnitor_conj_whiskerLeft e N).symm.trans
    ((congrArg F.map he).trans (F.map_leftUnitor_conj_whiskerRight e N))
  have hX := congrArg (fun α => NatTrans.app α X) h
  simp only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
    endofunctorMonoidalCategory_whiskerRight_app, endofunctorMonoidalCategory_leftUnitor_hom_app,
    endofunctorMonoidalCategory_leftUnitor_inv_app,
    endofunctorMonoidalCategory_rightUnitor_hom_app,
    endofunctorMonoidalCategory_rightUnitor_inv_app] at hX
  -- the components of the unitors of `C ⥤ C` are identities, up to definitional equality
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id] at hX
  exact hX.symm

end Functor

namespace CatCenter

variable {C : Type*} [Category* C] {p : CatCenter C} {G : C ⥤ C}

/-- A functor that commutes with `p` preserves the objects on which `p` acts as the identity. -/
theorem isIdentityOn.obj {X : C} (hX : p.isIdentityOn X) (hG : G.map (p.app X) = p.app (G.obj X)) :
    p.isIdentityOn (G.obj X) := by
  rw [isIdentityOn_iff] at hX ⊢
  rw [← hG, hX, G.map_id]

variable [IsIdempotentComplete C] (hp : IsIdempotentElem p)
  (hG : ∀ X, G.map (p.app X) = p.app (G.obj X))

/-- A functor that commutes with a central idempotent commutes with the formation of its image. -/
noncomputable def imageObjIso (X : C) : image hp (G.obj X) ≅ G.obj (image hp X) where
  hom := imageι hp (G.obj X) ≫ G.map (imageπ hp X)
  inv := G.map (imageι hp X) ≫ imageπ hp (G.obj X)
  hom_inv_id := by
    rw [Category.assoc, ← G.map_comp_assoc, imageπ_imageι, hG, app_imageπ, imageι_imageπ]
  inv_hom_id := by
    rw [Category.assoc, imageπ_imageι_assoc, ← hG, ← G.map_comp, app_imageπ, ← G.map_comp,
      imageι_imageπ, G.map_id]

/-- `imageObjIso` respects the inclusions of the images. -/
@[reassoc (attr := simp)]
theorem imageObjIso_hom_map_imageι (X : C) :
    (imageObjIso hp hG X).hom ≫ G.map (imageι hp X) = imageι hp (G.obj X) := by
  simp only [imageObjIso, Category.assoc, ← G.map_comp, imageπ_imageι, hG, imageι_app]

/-- The inverse of `imageObjIso` respects the inclusions of the images. -/
@[reassoc (attr := simp)]
theorem imageObjIso_inv_imageι (X : C) :
    (imageObjIso hp hG X).inv ≫ imageι hp (G.obj X) = G.map (imageι hp X) := by
  simp only [imageObjIso, Category.assoc, imageπ_imageι, ← hG, ← G.map_comp, imageι_app]

/-- A functor `G` that commutes with a central idempotent `p` commutes with the projection to the
image of `p`, where on the image `G` acts by restriction. -/
noncomputable def imageFunctorCompIso :
    G ⋙ imageFunctor hp ≅
      imageFunctor hp ⋙ p.isIdentityOn.lift (p.isIdentityOn.ι ⋙ G)
        (fun X => X.property.obj (hG X.obj)) :=
  NatIso.ofComponents (fun X => p.isIdentityOn.isoMk (imageObjIso hp hG X)) (by
    intro X Y f
    refine ObjectProperty.hom_ext _ ?_
    -- the components of the two composite functors are definitionally these morphisms
    change ((imageFunctor hp).map (G.map f)).hom ≫ (imageObjIso hp hG Y).hom =
      (imageObjIso hp hG X).hom ≫ G.map ((imageFunctor hp).map f).hom
    have : IsSplitMono (G.map (imageι hp Y)) := .mk'
      { retraction := G.map (imageπ hp Y), id := by rw [← G.map_comp, imageι_imageπ, G.map_id] }
    rw [← cancel_mono (G.map (imageι hp Y))]
    simp only [Category.assoc, imageObjIso_hom_map_imageι, imageFunctor_map_hom_imageι,
      ← G.map_comp]
    rw [G.map_comp, imageObjIso_hom_map_imageι_assoc])

/-- The components of `imageFunctorCompIso` are `imageObjIso`. -/
@[simp]
theorem imageFunctorCompIso_hom_app_hom (X : C) :
    ((imageFunctorCompIso hp hG).hom.app X).hom = (imageObjIso hp hG X).hom := (rfl)

/-- The components of the inverse of `imageFunctorCompIso`. -/
@[simp]
theorem imageFunctorCompIso_inv_app_hom (X : C) :
    ((imageFunctorCompIso hp hG).inv.app X).hom = (imageObjIso hp hG X).inv := (rfl)

end CatCenter

end CategoryTheory
