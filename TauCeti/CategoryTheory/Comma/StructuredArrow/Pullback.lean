/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Comma.Pullback

/-!
# Structured arrow categories as pullbacks

Mathlib's `StructuredArrow.proj` and `StructuredArrow.pre` exhibit the category of
arrows into the values of a composite functor as a pullback in `Cat`. This is the case of the
universal property of comma categories in `TauCeti.CategoryTheory.Comma.Pullback` in which the first
functor is constant.

For the costructured arrows, `CostructuredArrow p d` is the strict pullback of `p : C ⥤ D` along the
forgetful functor `Over d ⥤ D`. This is stated as the universal property for functors from a
category in any universes, because the objects of these categories lie in different universes in
general: a functor to `CostructuredArrow p d` is determined by its composites with
`CostructuredArrow.proj` and `CostructuredArrow.toOver`, and every compatible pair of functors comes
from one.

## Main results

* `CategoryTheory.StructuredArrow.isPullback_proj_pre`: the pullback square in `Cat` for the
  structured arrows of a composite functor.
* `CategoryTheory.CostructuredArrow.map_comp_proj` and
  `CategoryTheory.CostructuredArrow.map_comp_toOver`: the compatibility of these composites with
  `CostructuredArrow.map`.
* `CategoryTheory.CostructuredArrow.functor_ext`: a functor to a costructured arrow category is
  determined by its composite with the projection and by the structure maps of its values.
* `CategoryTheory.CostructuredArrow.functor_ext_of_comp_toOver` and
  `CategoryTheory.Functor.exists_costructuredArrow_comp_proj_eq_and_comp_toOver_eq`: uniqueness and
  existence of the functor to `CostructuredArrow p d` with given composites.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1, for the simplicial comma construction.
-/

public section

universe u v w

namespace CategoryTheory.StructuredArrow
open Limits

variable {B C : Type (max u v)} {D : Type w} [Category.{v} B] [Category.{v} C] [Category.{v} D]

/-- The structured arrow category of a composite `F ⋙ T` is the strict pullback of
`F` along the projection from the structured arrow category of `T`. -/
theorem isPullback_proj_pre (x : D) (F : B ⥤ C) (T : C ⥤ D) :
    IsPullback (StructuredArrow.proj x (F ⋙ T)).toCatHom
      (StructuredArrow.pre x F T).toCatHom F.toCatHom (StructuredArrow.proj x T).toCatHom := by
  -- By definition `StructuredArrow x T` is the comma category `Comma (Functor.fromPUnit x) T`, with
  -- `proj` the second projection, and `pre x F T` is `Comma.preRight _ F T`.
  have h (s : PullbackCone F.toCatHom (StructuredArrow.proj x T).toCatHom) :=
    Comma.exists_comp_preRight_eq_and_comp_snd_eq s.snd.toFunctor s.fst.toFunctor
      (congrArg Cat.Hom.toFunctor s.condition).symm
  choose lift hsnd hfst using h
  exact .of_isLimit' ⟨rfl⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ (lift s).toCatHom)
    (fun s ↦ Cat.ext (hfst s)) (fun s ↦ Cat.ext (hsnd s)) fun s m h₁ h₂ ↦
      Cat.ext (Comma.functor_ext_of_comp_preRight
        ((congrArg Cat.Hom.toFunctor h₂).trans (hsnd s).symm)
        ((congrArg Cat.Hom.toFunctor h₁).trans (hfst s).symm)))

end CategoryTheory.StructuredArrow

namespace CategoryTheory.CostructuredArrow

variable {J C D : Type*} [Category* J] [Category* C] [Category* D] {p : C ⥤ D} {d : D}

/-- Composing the structure maps with a morphism of `D` does not change the objects of `C`. -/
lemma map_comp_proj {d' : D} (f : d ⟶ d') : map f ⋙ proj p d' = proj p d := (rfl)

/-- The functors to the categories `Over d` are natural in `d`: composing the structure maps with a
morphism of `D` corresponds to `Over.map`. -/
lemma map_comp_toOver {d' : D} (f : d ⟶ d') : map f ⋙ toOver p d' = toOver p d ⋙ Over.map f :=
  (rfl)

/-- A functor to a costructured arrow category is determined by its composite with the projection
and by the structure maps of its values. -/
theorem functor_ext {F G : J ⥤ CostructuredArrow p d} (h : F ⋙ proj p d = G ⋙ proj p d)
    (h' : ∀ j, p.map (eqToHom congr(($h).obj j)) ≫ (G.obj j).hom = (F.obj j).hom) : F = G := by
  refine Functor.ext (fun j ↦ obj_ext _ _ congr(($h).obj j) (h' j)) fun i j f ↦ ?_
  apply (proj p d).map_injective
  simpa [eqToHom_map] using Functor.congr_hom h f

/-- A functor to `CostructuredArrow p d` is determined by its composites with the functors to `C`
and to `Over d`. -/
theorem functor_ext_of_comp_toOver {F G : J ⥤ CostructuredArrow p d}
    (h : F ⋙ proj p d = G ⋙ proj p d) (h' : F ⋙ toOver p d = G ⋙ toOver p d) : F = G := by
  refine functor_ext h fun j ↦ ?_
  simpa [Over.eqToHom_left, eqToHom_map] using Over.w (eqToHom congr(($h').obj j))

end CategoryTheory.CostructuredArrow

namespace CategoryTheory.Functor

variable {J C D : Type*} [Category* J] [Category* C] [Category* D]

/-- A functor to `C` and a functor to `Over d` with the same composite to `D` come from a functor to
`CostructuredArrow p d`. It is unique by
`CategoryTheory.CostructuredArrow.functor_ext_of_comp_toOver`. -/
theorem exists_costructuredArrow_comp_proj_eq_and_comp_toOver_eq (s : J ⥤ C) {p : C ⥤ D} {d : D}
    (t : J ⥤ Over d) (h : s ⋙ p = t ⋙ Over.forget d) :
    ∃ F : J ⥤ CostructuredArrow p d,
      F ⋙ CostructuredArrow.proj p d = s ∧ F ⋙ CostructuredArrow.toOver p d = t := by
  refine ⟨s.toCostructuredArrow p d (fun j ↦ eqToHom congr(($h).obj j) ≫ (t.obj j).hom)
    fun {i j} g ↦ ?_, toCostructuredArrow_comp_proj _ _ _ _ _,
    CostructuredArrow.functor_ext h fun j ↦ ?_⟩
  · have := Functor.congr_hom h g
    simp_all
  · simp

end CategoryTheory.Functor
