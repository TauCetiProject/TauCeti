/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.MorphismProperty.RelativeCompactification

/-!
# Building triangular compactifications one diagonal at a time

Suppose we have constructed entries of a triangular diagram at distance at most
`k` from its diagonal. Write `Aᵢ` for the entry at `(i, i+k)`. To extend by one
layer, factor each arrow `Aᵢ ⟶ Aᵢ₊₁` through an object `Bᵢ` in position
`(i, i+k+1)`. The next arrows to factor are precisely the composites
`Bᵢ ⟶ Aᵢ₊₁ ⟶ Bᵢ₊₁`.

A row consists of the category indexing choices so far together with these objects
and arrows as diagrams on it. Each step uses relative compactifications in a
discrete functor category, so all the choices on the next layer are simultaneous.
The equality `horizontal_vertical` says exactly that the new squares commute.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.21.
-/

@[expose] public section

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- A family of strings of `n` composable arrows, indexed by a category of choices. -/
structure CompactificationRow (C : Type u) [Category.{v} C] (n : ℕ) where
  /-- The category of choices on preceding layers. -/
  Index : Type (max u v)
  /-- Morphisms compare choices on the preceding layers. -/
  [category : SmallCategory Index]
  /-- Objects of the row, as diagrams on the indexing category. -/
  obj : Fin (n + 1) → Index ⥤ C
  /-- Adjacent arrows to factor for the next row. -/
  arrow (i : Fin n) : obj i.castSucc ⟶ obj i.succ

attribute [instance] CompactificationRow.category

namespace CompactificationRow

variable {n : ℕ} (E₂ E₁ : MorphismProperty C)

/-- The initial row is the specified chain, with no choices yet. -/
def initial (F : ComposableArrows C n) : CompactificationRow C n where
  Index := Discrete (PUnit.{max u v + 1})
  obj i := (Functor.const _).obj (F.obj i)
  arrow i := (Functor.const _).map (F.map (homOfLE i.castSucc_le_succ))

variable (R : CompactificationRow C (n + 1))

/-- Bundle a family of entries of a row into one discrete diagram. -/
def entries (s : Fin (n + 1) → Fin (n + 2)) : R.Index ⥤ Discrete (Fin (n + 1)) ⥤ C where
  obj d := Discrete.functor fun i ↦ (R.obj (s i)).obj d
  map f := Discrete.natTrans fun i ↦ (R.obj (s i.as)).map f
  map_id d := by ext; exact Functor.map_id _ _
  map_comp f g := by ext; exact Functor.map_comp _ _ _

/-- The adjacent arrows of the row regarded as a single natural transformation. -/
def arrows : R.entries Fin.castSucc ⟶ R.entries Fin.succ where
  app d := Discrete.natTrans fun i ↦ (R.arrow i.as).app d
  naturality _ _ f := by ext i; exact (R.arrow i.as).naturality f

/-- The category of choices including the next row. -/
abbrev Step :=
  RelativeCompactification (E₂.functorCategory (Discrete (Fin (n + 1))))
    (E₁.functorCategory (Discrete (Fin (n + 1)))) R.arrows

/-- Forget the newly chosen row. -/
def forget : R.Step E₂ E₁ ⥤ R.Index :=
  RelativeCompactification.baseFunctor _ _ _

/-- The new object at a given position. -/
def middle (i : Fin (n + 1)) : R.Step E₂ E₁ ⥤ C :=
  RelativeCompactification.midFunctor _ _ _ ⋙
    (evaluation _ _).obj (Discrete.mk i)

/-- The first leg of a factorization, viewed as a horizontal map of the triangle. -/
def horizontal (i : Fin (n + 1)) :
    R.forget E₂ E₁ ⋙ R.obj i.castSucc ⟶ R.middle E₂ E₁ i where
  app d := d.data.i.app (Discrete.mk i)
  naturality _ _ f := (NatTrans.congr_app f.i_mid (Discrete.mk i)).symm

/-- The second leg, viewed as a vertical map of the triangle. -/
def vertical (i : Fin (n + 1)) :
    R.middle E₂ E₁ i ⟶ R.forget E₂ E₁ ⋙ R.obj i.succ where
  app d := d.data.p.app (Discrete.mk i)
  naturality _ _ f := NatTrans.congr_app f.mid_p (Discrete.mk i)

@[reassoc]
lemma horizontal_vertical (i : Fin (n + 1)) :
    R.horizontal E₂ E₁ i ≫ R.vertical E₂ E₁ i =
      Functor.whiskerLeft (R.forget E₂ E₁) (R.arrow i) := by
  ext d
  exact NatTrans.congr_app d.data.fac (Discrete.mk i)

lemma horizontal_mem (i : Fin (n + 1)) (d : R.Step E₂ E₁) :
    E₂ ((R.horizontal E₂ E₁ i).app d) :=
  d.data.hi (Discrete.mk i)

lemma vertical_mem (i : Fin (n + 1)) (d : R.Step E₂ E₁) :
    E₁ ((R.vertical E₂ E₁ i).app d) :=
  d.data.hp (Discrete.mk i)

/-- Move to the next row by following a vertical leg and the next horizontal leg. -/
def nextRow : CompactificationRow C n where
  Index := R.Step E₂ E₁
  obj := R.middle E₂ E₁
  arrow i := R.vertical E₂ E₁ i.castSucc ≫ R.horizontal E₂ E₁ i.succ

end CompactificationRow

end CategoryTheory.MorphismProperty
