/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The fibre product over a base as a functor of both factors

For an object `S` of a category `C` with pullbacks, `CategoryTheory.Over.fiberProduct S` is the
functor `Over S ⥤ Over S ⥤ C` sending `X` and `T` to the fibre product `T ×_S X`. For fixed `X` it
is base change along `X ⟶ S` followed by the forgetful functor, so it preserves pullbacks
(`CategoryTheory.Over.preservesLimitsOfShape_fiberProduct_obj`), but not the final object `S`. For a
morphism `f : X ⟶ Y` over `S` it gives the morphisms `T ×_S X ⟶ T ×_S Y`, which are natural in `T`.

The projection to the factor `X` is `CategoryTheory.Over.fiberProductSnd`. It is natural in `T`
(`CategoryTheory.Over.fiberProduct_obj_map_comp_fiberProductSnd`) and in `X`
(`CategoryTheory.Over.fiberProduct_map_app_comp_fiberProductSnd`). For pseudofunctors on the locally
discrete bicategory of `Cᵒᵖ`, the second fact is the commutative square
`CategoryTheory.Over.commSq_toLoc_op_fiberProductSnd`.

A morphism `y : Y.left ⟶ X` to a second object `X` of `C` makes `T ×_S Y` an object over `X`,
naturally in `T`. This is the functor `CategoryTheory.Over.fiberProductOver Y y`. It preserves
pullbacks too, because composition with `y` does (`CategoryTheory.Over.preservesLimitsOfShape_map`).
Natural transformations between such functors are given by
`CategoryTheory.Over.fiberProductOverHom` and `CategoryTheory.Over.fiberProductOverMap`.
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

omit [HasPullbacks C] in
/-- Composition with a morphism `y : Y ⟶ X`, as a functor from `Over Y` to `Over X`, preserves
connected limits, for instance pullbacks. -/
instance preservesLimitsOfShape_map {J : Type w} [Category.{w'} J] [IsConnected J] {X Y : C}
    (y : Y ⟶ X) : PreservesLimitsOfShape J (Over.map y) := by
  have : PreservesLimitsOfShape J (Over.map y ⋙ Over.forget X) := by
    rw [Over.mapForget_eq]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map y) (Over.forget X)

/-- The fibre product with a fixed object over `S` preserves connected limits, for instance
pullbacks. -/
instance preservesLimitsOfShape_fiberProduct_obj {J : Type w} [Category.{w'} J] [IsConnected J]
    (X : Over S) : PreservesLimitsOfShape J ((fiberProduct S).obj X) := by
  have : PreservesLimitsOfShape J (Over.pullback X.hom) :=
    (Over.mapPullbackAdj X.hom).rightAdjoint_preservesLimits.preservesLimitsOfShape
  rw [fiberProduct_obj]
  infer_instance

/-- The projection `T ×_S X ⟶ T` is natural in `T`. This is not a `simp` lemma, because `simp`
rewrites the map to `pullback.lift` first (`fiberProduct_obj_map`). -/
@[reassoc]
lemma fiberProduct_obj_map_comp_fst (X : Over S) {T T' : Over S} (g : T ⟶ T') :
    ((fiberProduct S).obj X).map g ≫ pullback.fst T'.hom X.hom =
      pullback.fst T.hom X.hom ≫ g.left :=
  pullback.lift_fst _ _ _

/-- The projection of the fibre product `T ×_S X` to the factor `X`. -/
noncomputable def fiberProductSnd (X T : Over S) : ((fiberProduct S).obj X).obj T ⟶ X.left :=
  pullback.snd T.hom X.hom

/-- `fiberProductSnd X T` is the second projection of the chosen pullback. -/
lemma fiberProductSnd_eq (X T : Over S) : fiberProductSnd X T = pullback.snd T.hom X.hom :=
  (rfl)

-- This lemma and the next are not `simp` lemmas: `simp` rewrites the maps on their left sides to
-- `pullback.lift` and `pullback.map` first (`fiberProduct_obj_map`, `fiberProduct_map_app`), so the
-- `simpNF` linter rejects them.
/-- The projection `T ×_S X ⟶ X` is natural in `T`. -/
@[reassoc]
lemma fiberProduct_obj_map_comp_fiberProductSnd (X : Over S) {T T' : Over S} (g : T ⟶ T') :
    ((fiberProduct S).obj X).map g ≫ fiberProductSnd X T' = fiberProductSnd X T :=
  pullback.lift_snd _ _ _

/-- The projection `T ×_S X ⟶ X` is natural in `X`. -/
@[reassoc]
lemma fiberProduct_map_app_comp_fiberProductSnd {X Y : Over S} (f : X ⟶ Y) (T : Over S) :
    ((fiberProduct S).map f).app T ≫ fiberProductSnd Y T = fiberProductSnd X T ≫ f.left :=
  (congrArg (· ≫ pullback.snd T.hom Y.hom) (fiberProduct_map_app f T)).trans
    (pullback.lift_snd _ _ _)

/-- Naturality in `X` of the projection `T ×_S X ⟶ X`, as a commutative square in the locally
discrete bicategory of `Cᵒᵖ`. -/
lemma commSq_toLoc_op_fiberProductSnd {X Y : Over S} (f : X ⟶ Y) (T : Over S) :
    CommSq (fiberProductSnd Y T).op.toLoc f.left.op.toLoc (((fiberProduct S).map f).app T).op.toLoc
      (fiberProductSnd X T).op.toLoc :=
  (CommSq.mk (fiberProduct_map_app_comp_fiberProductSnd f T)).op.flip.toLoc

/-! ### The fibre product over a second object

A morphism `y : Y.left ⟶ X` makes the fibre products `T ×_S Y` objects over `X`. -/

section FiberProductOver

variable (Y : Over S) {X : C} (y : Y.left ⟶ X)

/-- The functor sending `T` over `S` to the fibre product `T ×_S Y`, viewed over an object `X`
through a morphism `y : Y ⟶ X`, which need not be compatible with any map from `X` to `S`. It is
base change along `Y ⟶ S` followed by composition with `y`. -/
noncomputable abbrev fiberProductOver : Over S ⥤ Over X :=
  Over.pullback Y.hom ⋙ Over.map y

/-- The structure morphism of `T ×_S Y` over `X` is the projection to `Y` followed by `y`. -/
lemma fiberProductOver_obj_hom (T : Over S) :
    ((fiberProductOver Y y).obj T).hom = fiberProductSnd Y T ≫ y :=
  (rfl)

variable {Y y} {Y' : Over S} {y' : Y'.left ⟶ X}

/-- A natural transformation `T ×_S Y' ⟶ T ×_S Y` that is compatible with the morphisms to `X`, as
a natural transformation of functors to `Over X`. -/
noncomputable def fiberProductOverHom (α : (fiberProduct S).obj Y' ⟶ (fiberProduct S).obj Y)
    (h : ∀ T, α.app T ≫ fiberProductSnd Y T ≫ y = fiberProductSnd Y' T ≫ y') :
    fiberProductOver Y' y' ⟶ fiberProductOver Y y where
  app T := Over.homMk (α.app T) (h T)
  -- The morphisms underlying those of `fiberProductOver Y y` are those of `fiberProduct S`.
  naturality _ _ g := Over.OverMorphism.ext (α.naturality g)

/-- The morphism of `C` underlying the component of `fiberProductOverHom α h` at `T` is `α_T`. -/
@[simp]
lemma fiberProductOverHom_app_left (α : (fiberProduct S).obj Y' ⟶ (fiberProduct S).obj Y)
    (h : ∀ T, α.app T ≫ fiberProductSnd Y T ≫ y = fiberProductSnd Y' T ≫ y') (T : Over S) :
    ((fiberProductOverHom α h).app T).left = α.app T :=
  (rfl)

variable (y) in
/-- A morphism `g : Y' ⟶ Y` over `S` induces morphisms `T ×_S Y' ⟶ T ×_S Y` of objects over `X`,
natural in `T`, where `Y'` lies over `X` through `g` and `y`. -/
noncomputable abbrev fiberProductOverMap (g : Y' ⟶ Y) :
    fiberProductOver Y' (g.left ≫ y) ⟶ fiberProductOver Y y :=
  fiberProductOverHom ((fiberProduct S).map g)
    (fiberProduct_map_app_comp_fiberProductSnd_assoc g · y)

end FiberProductOver

end CategoryTheory.Over
