/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal

/-!
# Tensoring morphisms in a filtered 2-colimit

For the filtered 2-colimit, fully faithful transitions give fully faithful stage inclusions
by `full_ι` and `faithful_ι`. The final square specializes the comparison to these inclusions.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

variable (F) [IsFilteredOrEmpty J]

variable {i j : J} [MonoidalCategory (F.obj (.mk i))] [MonoidalCategory (F.obj (.mk j))]
  (a : i ⟶ j) [(F.map a.toLoc).toFunctor.Monoidal]

/-- Transporting two colimit arrows to a later stage and tensoring there agrees with
tensoring at the original stage, via the tensor comparisons at both endpoints. -/
@[reassoc]
theorem tensorHomAt_transition [(ι F i).Full] [(ι F j).Full] [(ι F j).Faithful]
    {X Y X' Y' : F.obj (.mk i)} (f : (ι F i).obj X ⟶ (ι F i).obj Y)
    (g : (ι F i).obj X' ⟶ (ι F i).obj Y') :
    Cocone.tensorHomAt (ιCocone F) j
        ((ιCompIso (F := F) a).hom.app X ≫ f ≫ (ιCompIso (F := F) a).inv.app Y)
        ((ιCompIso (F := F) a).hom.app X' ≫ g ≫ (ιCompIso (F := F) a).inv.app Y') ≫
      (Cocone.tensorStageIso (ιCocone F) a Y Y').hom =
    (Cocone.tensorStageIso (ιCocone F) a X X').hom ≫ Cocone.tensorHomAt (ιCocone F) i f g :=
  Cocone.tensorHomAt_transition (ιCocone F) a f g

end TauCeti.CategoryTheory.FilteredTwoColimit
