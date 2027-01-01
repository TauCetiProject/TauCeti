/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Properties of objects of a pseudofunctor on a category

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor and `P : F.ObjectProperty` a property of the
objects of its fibres which is invariant under isomorphism. This file compares the property `P` for
pullbacks which are isomorphic but not equal: the pullback along a composite and the iterated
pullback, and, for `C = Over S` and `P` also stable under pullback, the pullbacks along two
morphisms over `S` with the same underlying morphism.

## Main results

* `CategoryTheory.Pseudofunctor.ObjectProperty.prop_map_comp_iff`: pullback along a composite.
* `CategoryTheory.Pseudofunctor.ObjectProperty.prop_map_homMk_left_iff`: pullback along a morphism
  over `S` with a prescribed underlying morphism.
-/

public section

universe v' u' v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (P : F.ObjectProperty)

/-- For a property invariant under isomorphism, pullback along a composite and iterated pullback
have it at the same time. -/
lemma prop_map_comp_iff [P.IsClosedUnderIsomorphisms] {U V W : C} (g : V ⟶ U) (f : W ⟶ V)
    (M : F.obj (.mk (op U))) :
    P.prop _ ((F.map (f ≫ g).op.toLoc).toFunctor.obj M) ↔
      P.prop _ ((F.map f.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M)) :=
  (P.prop _).prop_iff_of_iso (F.compIso g.op f.op (f ≫ g).op rfl M)

/-- Let `F` be a pseudofunctor on the objects over `S`, and let `P` be stable under pullback and
invariant under isomorphism. The pullback along a morphism `r : T' ⟶ T` over `S` has `P` if and only
if the pullback along the morphism to `T` with the same underlying morphism, whose source is
`T'.left` with the structure morphism `r.left ≫ T.hom`, has `P`. -/
lemma prop_map_homMk_left_iff {S : C} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (P : F.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms] {T T' : Over S}
    (r : T' ⟶ T) (x : F.obj (.mk (op T))) :
    P.prop _ ((F.map (Over.homMk r.left : Over.mk (r.left ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj
        x) ↔ P.prop _ ((F.map r.op.toLoc).toFunctor.obj x) := by
  let e : Over.mk (r.left ≫ T.hom) ≅ T' := Over.isoMk (Iso.refl _)
  have he : e.hom ≫ r = (Over.homMk r.left : Over.mk (r.left ≫ T.hom) ⟶ T) := by ext; simp [e]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← (Iso.inv_comp_eq e).mpr he.symm]
    exact (P.prop_map_comp_iff _ e.inv x).mpr (P.map_obj h _)
  · rw [← he]
    exact (P.prop_map_comp_iff r e.hom x).mpr (P.map_obj h _)

end CategoryTheory.Pseudofunctor.ObjectProperty
