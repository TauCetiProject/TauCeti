/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The fibre product over a base as a functor of both factors

For an object `S` of a category `C` with pullbacks, `CategoryTheory.Over.fiberProduct S` is the
functor `Over S ⥤ Over S ⥤ C` sending `X` and `T` to the fibre product `T ×_S X`. For fixed `X` it
is base change along `X ⟶ S` followed by the forgetful functor, so it preserves pullbacks
(`CategoryTheory.Over.preservesLimitsOfShape_fiberProduct_obj`), but not the final object `S`. For a
morphism `f : X ⟶ Y` over `S` it gives the morphisms `T ×_S X ⟶ T ×_S Y`, which are natural in `T`.
-/

public section

open CategoryTheory.Limits

universe w' w v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] [HasPullbacks C] (S : C)

/-- The fibre product over `S` as a functor of both factors: it sends `X` and `T` to `T ×_S X`. -/
@[expose, simps! obj_obj obj_map]
noncomputable def fiberProduct : Over S ⥤ Over S ⥤ C where
  obj X := (Over.pullback X.hom ⋙ Over.map X.hom) ⋙ Over.forget S
  map f := Functor.whiskerRight (Over.pullbackCompMapNatTrans f.left (Over.w f)) (Over.forget S)

variable {S}

/-- The fibre product with `X` is base change along `X ⟶ S`, viewed in `C`. -/
lemma fiberProduct_obj (X : Over S) :
    (fiberProduct S).obj X = Over.pullback X.hom ⋙ Over.forget X.left :=
  (Functor.assoc _ _ _).trans
    (congrArg (Over.pullback X.hom ⋙ ·) (Over.mapForget_eq X.hom))

/-- A morphism `f : X ⟶ Y` over `S` acts on `T ×_S X` as the identity of `T` times `f`. -/
@[simp]
lemma fiberProduct_map_app {X Y : Over S} (f : X ⟶ Y) (T : Over S) :
    ((fiberProduct S).map f).app T =
      pullback.map T.hom X.hom T.hom Y.hom (𝟙 _) f.left (𝟙 _) (by simp) (by simp) :=
  Over.pullbackCompMapNatTrans_app_left f.left (Over.w f) T

/-- The fibre product with a fixed object over `S` preserves connected limits, for instance
pullbacks. -/
instance preservesLimitsOfShape_fiberProduct_obj {J : Type w} [Category.{w'} J] [IsConnected J]
    (X : Over S) : PreservesLimitsOfShape J ((fiberProduct S).obj X) := by
  have : PreservesLimitsOfShape J (Over.pullback X.hom) :=
    (Over.mapPullbackAdj X.hom).rightAdjoint_preservesLimits.preservesLimitsOfShape
  rw [fiberProduct_obj]
  infer_instance

end CategoryTheory.Over
