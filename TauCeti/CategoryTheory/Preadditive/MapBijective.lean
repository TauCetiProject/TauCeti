/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.CategoryTheory.Functor.MapBijective

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Bijectivity on morphisms into a colimit

For an additive functor `G`, the objects `Y` such that `G` is bijective on the morphisms from the
objects of a class `Q` to `Y` are closed under the colimits that the functors `Hom(X, -)` and `Hom(G
X, G -)` preserve for all `X` in `Q`
(`CategoryTheory.Functor.rightMapBijective_isClosedUnderColimitsOfShape`). For coproducts and
compact objects `X` this is a step in proofs of full faithfulness.
-/

public section

open CategoryTheory Limits Opposite

universe v v' u u'

namespace CategoryTheory.Functor

open TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (G : C ⥤ D) [G.Additive]

/-- **Colimits in the second variable.** If the additive Hom functor of `X` and the composite of `G`
with the additive Hom functor of `G.obj X` preserve a colimit, and `G` is bijective on the morphisms
from `X` to the objects of the diagram, then `G` is bijective on the morphisms from `X` to the
colimit. -/
theorem map_bijective_of_isColimit {J : Type*} [Category* J] {X : C} {K : J ⥤ C} {c : Cocone K}
    (hc : IsColimit c) [PreservesColimit K (preadditiveCoyoneda.obj (op X))]
    [PreservesColimit K (G ⋙ preadditiveCoyoneda.obj (op (G.obj X)))]
    (h : ∀ j, Function.Bijective (G.map : (X ⟶ K.obj j) → (G.obj X ⟶ G.obj (K.obj j)))) :
    Function.Bijective (G.map : (X ⟶ c.pt) → (G.obj X ⟶ G.obj c.pt)) := by
  let α : preadditiveCoyoneda.obj (op X) ⋙ AddCommGrpCat.uliftFunctor.{v'} ⟶
      (G ⋙ preadditiveCoyoneda.obj (op (G.obj X))) ⋙ AddCommGrpCat.uliftFunctor.{v} :=
    { app Y := AddCommGrpCat.ofHom
        { toFun := ULift.map (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y))
          map_zero' := congrArg ULift.up (G.map_zero X Y)
          map_add' := fun f g ↦ congrArg ULift.up (G.mapAddHom.map_add f.down g.down) }
      naturality _ _ f := by
        ext g
        exact congrArg ULift.up (G.map_comp g.down f) }
  -- Both Hom groups now lie in the same universe, and the component is the lift of G.map.
  have hα (Y : C) : IsIso (α.app Y) ↔
      Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y)) :=
    (ConcreteCategory.isIso_iff_bijective (α.app Y)).trans ULift.map_bijective
  exact (hα _).1 (isIso_app_coconePt_of_forall_isIso_app α hc fun j ↦ (hα _).2 (h j))

/-- Let `Q` be a class of objects `X` such that the additive Hom functor of `X` and the composite of
`G` with the additive Hom functor of `G.obj X` preserve the colimits of shape `J`. Then the objects
`Y` such that `G` is bijective on the morphisms from the objects of `Q` to `Y` are closed under the
colimits of shape `J`. -/
theorem rightMapBijective_isClosedUnderColimitsOfShape {Q : ObjectProperty C} (J : Type*)
    [Category* J]
    (hQ : ∀ X, Q X → PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op X)))
    (hGQ : ∀ X, Q X →
      PreservesColimitsOfShape J (G ⋙ preadditiveCoyoneda.obj (op (G.obj X)))) :
    (G.rightMapBijective Q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro Y ⟨h⟩
    refine rightMapBijective_iff.mpr fun X hX ↦ ?_
    have := hQ X hX
    have := hGQ X hX
    exact G.map_bijective_of_isColimit h.isColimit fun j ↦
      rightMapBijective_iff.mp (h.prop_diag_obj j) X hX

end CategoryTheory.Functor
