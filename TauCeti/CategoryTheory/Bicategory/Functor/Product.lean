/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Cartesian products of pseudofunctors

The product of two pseudofunctors between arbitrary bicategories acts componentwise
on objects, arrows and 2-cells. Its identity and composition comparisons are the
products of the given comparisons. All coherence equations hold componentwise.

This supplies the product operation needed to iterate a binary tensor pseudofunctor,
without requiring strictness of either factor or either comparison.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]
  {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- The cartesian product of two pseudofunctors, with componentwise comparisons. -/
@[expose]
def prod (F : Pseudofunctor B C) (G : Pseudofunctor D E) :
    Pseudofunctor (B × D) (C × E) where
  obj a := (F.obj a.1, G.obj a.2)
  map f := (F.map f.1, G.map f.2)
  map₂ η := (F.map₂ η.1, G.map₂ η.2)
  map₂_id f := Prod.ext (F.map₂_id f.1) (G.map₂_id f.2)
  map₂_comp η θ := Prod.ext (F.map₂_comp η.1 θ.1) (G.map₂_comp η.2 θ.2)
  mapId a := Iso.prod (F.mapId a.1) (G.mapId a.2)
  mapComp f g := Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)
  map₂_whisker_left f η := Prod.ext
    (F.map₂_whisker_left f.1 η.1) (G.map₂_whisker_left f.2 η.2)
  map₂_whisker_right η g := Prod.ext
    (F.map₂_whisker_right η.1 g.1) (G.map₂_whisker_right η.2 g.2)
  map₂_associator f g h := Prod.ext
    (F.map₂_associator f.1 g.1 h.1) (G.map₂_associator f.2 g.2 h.2)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f.1) (G.map₂_left_unitor f.2)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f.1) (G.map₂_right_unitor f.2)

end CategoryTheory.Pseudofunctor
