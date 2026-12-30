/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift

/-!
# Maps of nerves of functors between categories in different universes

Mathlib's `CategoryTheory.nerveMap` asks that the source and the target of a functor have the same
universes of objects and of morphisms. The map of nerves makes sense as soon as both nerves lie in
the same `SSet.{max u v w}`: `CategoryTheory.nerveMapHetero F` is the map of nerves of a functor
`F : A ⥤ C` for `A` with objects in `Type (max u v)` and morphisms in `Type w`, and `C` with objects
in `Type (max u w)` and morphisms in `Type v`. The roles of `A` and `C` are symmetric, so this also
covers the functors `C ⥤ A`.

For `w = 0` the source can be the category of simplices of a simplicial set `S : SSet.{max u v}`,
which has its objects in `Type (max u v)` and its morphisms in `Type`, and the target any category
with objects in `Type u` and morphisms in `Type v`.

Not every pair of nerves in the same universe has this form. For example, the forgetful functor
`Over b ⥤ B` needs in general a further universe, common to the morphisms of both categories;
`CategoryTheory.nerve.overForget` is its map of nerves. With such a fourth universe every universe
would occur only inside a `max` in the type of `CategoryTheory.nerveMapHetero`, so that none could
be read off from the two categories; the linter `checkUnivs` rejects such a definition.

For a source with objects and morphisms in the universe of the two nerves,
`CategoryTheory.Functor.nerveMapMax` allows the target to have objects in `Type u` and morphisms in
`Type v` independently. This includes evaluation from a functor category.

## Main declarations

* `CategoryTheory.Functor.nerveMapMax`: the map from a source with both universes `max u v`, with
  component formula `nerveMapMax_app`, formulas for vertices, edges and `nerve.objEquiv`,
  and composition with `nerveMap` on either side. It agrees with `nerveMapHetero` for target objects
  in `Type (max u v)` and with `nerveMap` when all universes agree.
* `CategoryTheory.nerveMapHetero`: the map `nerve A ⟶ nerve C` given by `F : A ⥤ C`.
* `CategoryTheory.nerveMapHetero_eq_nerveMap`: it is `nerveMap F` when that is defined.
* `CategoryTheory.nerveMap_comp_nerveMapHetero`, `CategoryTheory.nerveMapHetero_comp_nerveMap`:
  compatibility with composition of functors on either side.
* `CategoryTheory.nerveMapHetero_comp_nerveMapHetero`: the maps of nerves of `F : A ⥤ C` and
  `G : C ⥤ A'` compose to `nerveMap (F ⋙ G)`.
* `CategoryTheory.nerveMap_asSmall_comp`: `nerveMapHetero F` is, up to the canonical isomorphisms,
  the map of nerves of `F` seen as a functor `AsSmall A ⥤ AsSmall C`.
-/

public section

open Opposite Simplicial

universe w v u

namespace CategoryTheory

variable {A : Type (max u v)} [Category.{w} A] {C : Type (max u w)} [Category.{v} C]

/-- The map of nerves of a functor `F : A ⥤ C`, where `A` has its objects in `Type (max u v)` and
its morphisms in `Type w`, and `C` has its objects in `Type (max u w)` and its morphisms in
`Type v`. It applies `F` to strings of composable arrows, as `CategoryTheory.nerveMap` does. -/
def nerveMapHetero (F : A ⥤ C) : nerve A ⟶ nerve C where
  app _ := ↾fun s ↦ (F.mapComposableArrows _).obj s

lemma nerveMapHetero_app (F : A ⥤ C) {n : SimplexCategoryᵒᵖ} (s : (nerve A).obj n) :
    (nerveMapHetero F).app n s = (F.mapComposableArrows n.unop.len).obj s :=
  (rfl)

@[simp]
lemma nerve.objEquiv_nerveMapHetero_app (F : A ⥤ C) {n : ℕ} (s : (nerve A) _⦋n⦌) :
    nerve.objEquiv ((nerveMapHetero F).app (op ⦋n⦌) s) =
      (F.mapComposableArrows n).obj (nerve.objEquiv s) := by
  rw [nerve.objEquiv_eq, nerve.objEquiv_eq, nerveMapHetero_app]

@[simp]
lemma nerveMapHetero_app_objEquiv_symm (F : A ⥤ C) {n : ℕ} (s : ComposableArrows A n) :
    (nerveMapHetero F).app (op ⦋n⦌) (nerve.objEquiv.symm s) =
      nerve.objEquiv.symm ((F.mapComposableArrows n).obj s) :=
  nerve.objEquiv.injective (by simp)

/-- The map of nerves of `F` sends the vertex of an object to the vertex of its image. -/
@[simp]
lemma nerveMapHetero_app_nerveEquiv_symm (F : A ⥤ C) (a : A) :
    (nerveMapHetero F).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (F.obj a) :=
  F.mapComposableArrows_obj_mk₀ a

/-- The map of nerves of `F` sends the edge of a morphism to the edge of its image. -/
lemma nerve.edgeMk_map_nerveMapHetero_edge (F : A ⥤ C) {a b : A} (f : a ⟶ b) :
    ((nerve.edgeMk f).map (nerveMapHetero F)).edge = (nerve.edgeMk (F.map f)).edge :=
  F.mapComposableArrows_obj_mk₁ f

/-- For categories with objects in `Type (max u v)` and morphisms in `Type v`, where Mathlib's
`nerveMap` applies, both maps of nerves agree. -/
lemma nerveMapHetero_eq_nerveMap {A' C' : Type (max u v)} [Category.{v} A'] [Category.{v} C']
    (F : A' ⥤ C') : nerveMapHetero.{v, v, u} F = nerveMap F :=
  (rfl)

namespace Functor

variable {E : Type (max u v)} [Category.{max u v} E] {D : Type u} [Category.{v} D]

/-- The map of nerves of a functor whose source has both universes `max u v` and whose
target has objects in `Type u` and morphisms in `Type v`. -/
def nerveMapMax (F : E ⥤ D) : nerve E ⟶ nerve D where
  app _ := ↾fun s ↦ (F.mapComposableArrows _).obj s

/-- The map applies the functor to the string of composable arrows in each degree. -/
lemma nerveMapMax_app (F : E ⥤ D) {n : SimplexCategoryᵒᵖ} (s : (nerve E).obj n) :
    F.nerveMapMax.app n s = (F.mapComposableArrows n.unop.len).obj s :=
  (rfl)

/-- Under the simplex equivalence, the map applies the functor to the string of arrows. -/
@[simp]
lemma objEquiv_nerveMapMax_app (F : E ⥤ D) {n : ℕ} (s : (nerve E) _⦋n⦌) :
    nerve.objEquiv (F.nerveMapMax.app (op ⦋n⦌) s) =
      (F.mapComposableArrows n).obj (nerve.objEquiv s) := by
  rw [nerve.objEquiv_eq, nerve.objEquiv_eq, nerveMapMax_app]

/-- The simplex of a string of arrows maps to the simplex of its image. -/
@[simp]
lemma nerveMapMax_app_objEquiv_symm (F : E ⥤ D) {n : ℕ} (s : ComposableArrows E n) :
    F.nerveMapMax.app (op ⦋n⦌) (nerve.objEquiv.symm s) =
      nerve.objEquiv.symm ((F.mapComposableArrows n).obj s) :=
  nerve.objEquiv.injective (by simp)

/-- The map of nerves of `F` sends the vertex of an object to the vertex of its image. -/
@[simp]
lemma nerveMapMax_app_nerveEquiv_symm (F : E ⥤ D) (a : E) :
    F.nerveMapMax.app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (F.obj a) := by
  -- Unfold degree zero of the nerve to match the simplex type in nerveMapMax_app.
  erw [nerveMapMax_app]
  exact F.mapComposableArrows_obj_nerveEquiv_symm a

/-- The map of nerves of `F` sends the edge of a morphism to the edge of its image. -/
lemma edgeMk_map_nerveMapMax_edge (F : E ⥤ D) {a b : E} (f : a ⟶ b) :
    ((nerve.edgeMk f).map F.nerveMapMax).edge = (nerve.edgeMk (F.map f)).edge := by
  -- Unfold the nerve in degrees zero and one to match the endpoints and the edge simplex.
  erw [SSet.Edge.map_edge, nerve.edgeMk_edge, nerve.edgeMk_edge, nerveMapMax_app]
  exact F.mapComposableArrows_obj_mk₁ f

/-- Precomposition by a functor between categories with the source universes. -/
@[reassoc (attr := simp)]
lemma nerveMap_comp_nerveMapMax {E' : Type (max u v)} [Category.{max u v} E'] (G : E' ⥤ E)
    (F : E ⥤ D) : nerveMap G ≫ F.nerveMapMax = (G ⋙ F).nerveMapMax :=
  (rfl)

/-- Postcomposition by a functor between categories with the target universes. -/
@[reassoc (attr := simp)]
lemma nerveMapMax_comp_nerveMap {D' : Type u} [Category.{v} D'] (F : E ⥤ D)
    (H : D ⥤ D') : F.nerveMapMax ≫ nerveMap H = (F ⋙ H).nerveMapMax :=
  (rfl)

/-- When the target objects also lie in `Type (max u v)`, the two maps of nerves agree. -/
lemma nerveMapMax_eq_nerveMapHetero {D' : Type (max u v)} [Category.{v} D'] (F : E ⥤ D') :
    nerveMapMax.{v, max u v} F = nerveMapHetero.{max u v, v, u} F :=
  (rfl)

/-- When all object and morphism universes agree, the map is Mathlib's `nerveMap`. -/
lemma nerveMapMax_eq_nerveMap {E' D' : Type u} [Category.{u} E'] [Category.{u} D']
    (F : E' ⥤ D') : F.nerveMapMax = nerveMap F :=
  (nerveMapMax_eq_nerveMapHetero.{u, u} F).trans (nerveMapHetero_eq_nerveMap F)

end Functor

/-- The map of nerves of a composite `G ⋙ F` whose first functor `G` does not change the
universes. -/
@[reassoc (attr := simp)]
lemma nerveMap_comp_nerveMapHetero {A' : Type (max u v)} [Category.{w} A'] (G : A' ⥤ A)
    (F : A ⥤ C) : nerveMap G ≫ nerveMapHetero F = nerveMapHetero (G ⋙ F) :=
  (rfl)

/-- The map of nerves of a composite `F ⋙ H` whose second functor `H` does not change the
universes. -/
@[reassoc (attr := simp)]
lemma nerveMapHetero_comp_nerveMap {D : Type (max u w)} [Category.{v} D] (F : A ⥤ C)
    (H : C ⥤ D) : nerveMapHetero F ≫ nerveMap H = nerveMapHetero (F ⋙ H) :=
  (rfl)

/-- The map of nerves of a composite `F ⋙ G` whose second functor `G` goes back to the universes of
the source of `F`. -/
@[reassoc (attr := simp)]
lemma nerveMapHetero_comp_nerveMapHetero {A' : Type (max u v)} [Category.{w} A'] (F : A ⥤ C)
    (G : C ⥤ A') : nerveMapHetero.{w, v, u} F ≫ nerveMapHetero.{v, w, u} G = nerveMap (F ⋙ G) :=
  (rfl)

/-- Under the canonical isomorphisms of the nerves of `AsSmall A` and `AsSmall C` with those of `A`
and `C`, the map of nerves of the functor `AsSmall A ⥤ AsSmall C` given by `F` is
`nerveMapHetero F`. -/
@[reassoc]
lemma nerveMap_asSmall_comp (F : A ⥤ C) :
    nerveMap ((AsSmall.down : AsSmall.{0} A ⥤ A) ⋙ F ⋙ (AsSmall.up : C ⥤ AsSmall.{0} C)) ≫
        (nerve.asSmallZeroIso C).hom =
      (nerve.asSmallZeroIso A).hom ≫ nerveMapHetero F := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  induction n using SimplexCategory.rec with | _ n
  apply nerve.objEquiv.injective
  -- Both sides apply `F` to the string underlying `s`, by definition.
  simp only [NatTrans.comp_app_apply, nerve.objEquiv_nerveMapHetero_app,
    nerve.objEquiv_asSmallZeroIso_hom_app, nerve.objEquiv_nerveMap_app]
  rfl

end CategoryTheory
