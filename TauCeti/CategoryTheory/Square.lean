/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Square

/-!
# Commutative squares as functors out of `Fin 2 × Fin 2`

A commutative square in a category `C` is the same as a functor `Fin 2 × Fin 2 ⥤ C`. The square
of a functor `F` has corners `F (0, 0)`, `F (0, 1)`, `F (1, 0)` and `F (1, 1)`: its top and bottom
sides are the images of the morphisms `(i, 0) ⟶ (i, 1)`, and its left and right sides the images of
the morphisms `(0, j) ⟶ (1, j)`.

## Main declarations

* `CategoryTheory.Square.ofFunctor`: the square of a functor `Fin 2 × Fin 2 ⥤ C`.
* `CategoryTheory.Square.toFunctor`: the functor `Fin 2 × Fin 2 ⥤ C` of a square.
* `CategoryTheory.Square.ofFunctor_toFunctor`, `CategoryTheory.Square.toFunctor_ofFunctor`: the
  two constructions are inverse to each other.
-/

public section

universe v u v' u'

namespace CategoryTheory.Square

variable {C : Type u} [Category.{v} C]

/-- The commutative square of a functor `F : Fin 2 × Fin 2 ⥤ C`, with corners `F (0, 0)`,
`F (0, 1)`, `F (1, 0)` and `F (1, 1)`: its top and bottom sides are the images of the morphisms
`(i, 0) ⟶ (i, 1)`, and its left and right sides the images of the morphisms `(0, j) ⟶ (1, j)`. -/
@[expose, simps]
def ofFunctor (F : Fin 2 × Fin 2 ⥤ C) : Square C where
  f₁₂ := F.map ((𝟙 0, homOfLE (by decide : (0 : Fin 2) ≤ 1)) : ((0, 0) : Fin 2 × Fin 2) ⟶ (0, 1))
  f₁₃ := F.map ((homOfLE (by decide : (0 : Fin 2) ≤ 1), 𝟙 0) : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 0))
  f₂₄ := F.map ((homOfLE (by decide : (0 : Fin 2) ≤ 1), 𝟙 1) : ((0, 1) : Fin 2 × Fin 2) ⟶ (1, 1))
  f₃₄ := F.map ((𝟙 1, homOfLE (by decide : (0 : Fin 2) ≤ 1)) : ((1, 0) : Fin 2 × Fin 2) ⟶ (1, 1))
  fac := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- The square of the composite of a functor `Fin 2 × Fin 2 ⥤ C` with a functor `G` is the image
under `G` of its square. -/
@[simp]
lemma ofFunctor_comp {D : Type u'} [Category.{v'} D] (F : Fin 2 × Fin 2 ⥤ C) (G : C ⥤ D) :
    ofFunctor (F ⋙ G) = (ofFunctor F).map G :=
  rfl

/-- The functor `Fin 2 × Fin 2 ⥤ C` of a commutative square: the first coordinate selects the top
or bottom side of the square, and the second coordinate the left or right corner of that side. -/
@[expose]
def toFunctor (sq : Square C) : Fin 2 × Fin 2 ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (ComposableArrows.homMk₁ (F := .mk₁ sq.f₁₂) (G := .mk₁ sq.f₃₄) sq.f₁₃ sq.f₂₄ sq.fac))

/-- The functor of a square sends the corresponding morphism of `Fin 2 × Fin 2`
to the top side. -/
@[simp]
lemma toFunctor_map_f₁₂ (sq : Square C) :
    sq.toFunctor.map (X := (0, 0)) (Y := (0, 1))
        (@Prod.mk ((0 : Fin 2) ⟶ 0) ((0 : Fin 2) ⟶ 1) (𝟙 0) (homOfLE (by decide))) =
      sq.f₁₂ := by
  simp [toFunctor]

/-- The functor of a square sends the corresponding morphism of `Fin 2 × Fin 2`
to the left side. -/
@[simp]
lemma toFunctor_map_f₁₃ (sq : Square C) :
    sq.toFunctor.map (X := (0, 0)) (Y := (1, 0))
        (@Prod.mk ((0 : Fin 2) ⟶ 1) ((0 : Fin 2) ⟶ 0) (homOfLE (by decide)) (𝟙 0)) =
      sq.f₁₃ := by
  simp [toFunctor]

/-- The functor of a square sends the corresponding morphism of `Fin 2 × Fin 2`
to the right side. -/
@[simp]
lemma toFunctor_map_f₂₄ (sq : Square C) :
    sq.toFunctor.map (X := (0, 1)) (Y := (1, 1))
        (@Prod.mk ((0 : Fin 2) ⟶ 1) ((1 : Fin 2) ⟶ 1) (homOfLE (by decide)) (𝟙 1)) =
      sq.f₂₄ := by
  simp [toFunctor]

/-- The functor of a square sends the corresponding morphism of `Fin 2 × Fin 2`
to the bottom side. -/
@[simp]
lemma toFunctor_map_f₃₄ (sq : Square C) :
    sq.toFunctor.map (X := (1, 0)) (Y := (1, 1))
        (@Prod.mk ((1 : Fin 2) ⟶ 1) ((0 : Fin 2) ⟶ 1) (𝟙 1) (homOfLE (by decide))) =
      sq.f₃₄ := by
  simp [toFunctor]

/-- A commutative square is recovered from its functor `Fin 2 × Fin 2 ⥤ C`. -/
@[simp]
lemma ofFunctor_toFunctor (sq : Square C) : ofFunctor sq.toFunctor = sq := by
  cases sq
  simp [ofFunctor, toFunctor]

/-- A functor `Fin 2 × Fin 2 ⥤ C` is recovered from its square. -/
@[simp]
lemma toFunctor_ofFunctor (F : Fin 2 × Fin 2 ⥤ C) : (ofFunctor F).toFunctor = F := by
  -- After currying, both sides are arrows of `ComposableArrows C 1` between arrows of `C`. Their
  -- components agree up to identities and `eqToHom`s of definitional equalities of objects.
  refine Functor.curry_obj_injective (ComposableArrows.ext₁ (ComposableArrows.ext₁ rfl rfl ?_)
    (ComposableArrows.ext₁ rfl rfl ?_) ?_)
  · exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · ext <;> simp only [ComposableArrows.app', NatTrans.comp_app, eqToHom_app] <;>
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end CategoryTheory.Square
