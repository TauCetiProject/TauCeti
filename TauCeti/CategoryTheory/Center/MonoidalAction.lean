/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.End
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center

/-!
# The centre of a category with a monoidal action

Let `F : T ⥤ C ⥤ C` be a monoidal functor. The unit object of `C ⥤ C` is the identity functor, so
`F.mapEndTensorUnit e` is an element of the
centre of `C` for each `e : End (𝟙_ T)`. If `e` acts in the
same way on both sides of `N : T` (always true in a braided category), then the functor `F.obj N`
commutes with this central element.

## Main declarations

* `CategoryTheory.Functor.app_mapEndTensorUnit`: the components of the central element
  `F.mapEndTensorUnit e`.
* `CategoryTheory.Functor.map_app_mapEndTensorUnit`: `F.obj N` commutes with `F.mapEndTensorUnit e`.
-/

public section

namespace CategoryTheory

open MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

namespace Functor

variable {T C : Type*} [Category* T] [MonoidalCategory T] [Category* C]
  (F : T ⥤ C ⥤ C) [F.Monoidal]

/-- The components of the central element `F.mapEndTensorUnit e`. -/
@[simp]
theorem app_mapEndTensorUnit (e : End (𝟙_ T)) (X : C) :
    CatCenter.app (F.mapEndTensorUnit e) X = (LaxMonoidal.ε F).app X ≫ (F.map e.asHom).app X ≫
      (OplaxMonoidal.η F).app X :=
  congrArg (fun α => NatTrans.app α X) (F.mapEndTensorUnit_apply_asHom e)

/-- If `e` acts in the same way on both sides of `N`, then the functor `F.obj N` commutes with the
central element `F.mapEndTensorUnit e`. -/
theorem map_app_mapEndTensorUnit (e : End (𝟙_ T)) (N : T)
    (he : TauCeti.CirclesCommuteAt e.asHom N)
    (X : C) :
    (F.obj N).map (CatCenter.app (F.mapEndTensorUnit e) X) =
      CatCenter.app (F.mapEndTensorUnit e) ((F.obj N).obj X) := by
  have h := (TauCeti.circlesCommuteAt_iff _ _).1 (he.map F)
  rw [← F.mapEndTensorUnit_apply_asHom] at h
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

end CategoryTheory
