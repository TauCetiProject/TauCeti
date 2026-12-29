/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Functors which are full or faithful on the objects over an object

Let `F : E ⥤ H` be a functor and `e : E` an object. Fullness of the composite `Over.forget e ⋙ F`
says that for objects `X` and `Y` over `e` every morphism `F.obj X.left ⟶ F.obj Y.left` is the image
of a morphism over `e`, whether or not it is compatible with the morphisms to `F.obj e`. This is
stronger than fullness of `Over.post F`, for which see `TauCeti.CategoryTheory.Comma.Over.Post`.
This file states the consequences for `F.obj e` and for morphisms into a product `e ⨯ d`, regarded
as an object over `e` by the first projection:

* if `H` has zero morphisms and `Over.forget e ⋙ F` is full, then `F.obj e` is zero
  (`CategoryTheory.Functor.isZero_obj_of_full_overForget`);
* if `Over.forget e ⋙ F` is full, then for a fixed `x : T ⟶ e` every morphism
  `F.obj T ⟶ F.obj (e ⨯ d)` is the image of a pair `(x, y)`
  (`CategoryTheory.Functor.exists_map_prod_lift_eq_of_full_overForget`);
* if `Over.forget e ⋙ F` is faithful, then `y` is determined by `x` and the image of `(x, y)`
  (`CategoryTheory.Functor.eq_of_map_prod_lift_eq_of_faithful_overForget`).
-/

public section

universe v v' u u'

namespace CategoryTheory.Functor

open Limits

variable {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H] (F : E ⥤ H)

/-- If `F` is full on the objects over `e` and `H` has zero morphisms, then `F.obj e` is zero. -/
lemma isZero_obj_of_full_overForget [HasZeroMorphisms H] (e : E) [(Over.forget e ⋙ F).Full] :
    IsZero (F.obj e) := by
  -- The zero morphism of `F.obj e` is the image of an endomorphism of the terminal object over `e`.
  obtain ⟨g, hg⟩ := (Over.forget e ⋙ F).map_surjective (X := Over.mk (𝟙 e)) (Y := Over.mk (𝟙 e))
    (0 : F.obj e ⟶ F.obj e)
  rw [IsZero.iff_id_eq_zero, ← hg, Over.mkIdTerminal.hom_ext g (𝟙 _)]
  exact ((Over.forget e ⋙ F).map_id (Over.mk (𝟙 e))).symm

/-- If `F` is full on the objects over `e`, then for a fixed `x : T ⟶ e` every morphism into the
image of `e ⨯ d` is the image of a pair `(x, y)`. -/
lemma exists_map_prod_lift_eq_of_full_overForget {e d T : E} [HasBinaryProduct e d]
    [(Over.forget e ⋙ F).Full] (x : T ⟶ e) (f : F.obj T ⟶ F.obj (e ⨯ d)) :
    ∃ y : T ⟶ d, F.map (prod.lift x y) = f := by
  obtain ⟨g, rfl⟩ := (Over.forget e ⋙ F).map_surjective (X := Over.mk x)
    (Y := Over.mk (prod.fst : e ⨯ d ⟶ e)) f
  refine ⟨g.left ≫ prod.snd, congrArg F.map ?_⟩
  ext
  · simpa using (Over.w g).symm
  · simp

/-- If `F` is faithful on the objects over `e`, then in a pair `(x, y)` of morphisms into `e` and
`d`, the morphism `y` is determined by `x` and the image of the pair. -/
lemma eq_of_map_prod_lift_eq_of_faithful_overForget {e d T : E} [HasBinaryProduct e d]
    [(Over.forget e ⋙ F).Faithful] {x : T ⟶ e} {y y' : T ⟶ d}
    (h : F.map (prod.lift x y) = F.map (prod.lift x y')) : y = y' := by
  have := congrArg Over.Hom.left ((Over.forget e ⋙ F).map_injective
    (a₁ := (Over.homMk (prod.lift x y) : Over.mk x ⟶ Over.mk (prod.fst : e ⨯ d ⟶ e)))
    (a₂ := Over.homMk (prod.lift x y')) h)
  simpa using this =≫ prod.snd

end CategoryTheory.Functor
