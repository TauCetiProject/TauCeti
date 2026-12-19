/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Tactic.NormNum

/-!
# A quintet grid with nonidentity arrows and 2-cells

In the one-object category associated to the multiplicative monoid of natural numbers,
the squaring homomorphism defines a nonidentity endofunctor. A natural endomorphism of its
square is specified by any natural number, since multiplication is commutative.

Four quintet squares with components 2, 3, 5 and 7 form a grid. Whiskering on the right
squares a component, whereas whiskering on the left leaves it unchanged. Pasting rows first
has component `(2² * 3)² * (5² * 7) = 25200`. The double-category interchange law identifies
this with the column-first pasting. Thus the grid tests both orders on genuine 2-cells and
nonidentity boundaries.
-/

public section

namespace TauCeti.Examples.Quintet

open CategoryTheory TauCeti.StrictDoubleCategory
open scoped Bicategory

/-- The one-object category of the multiplicative monoid of natural numbers. -/
abbrev natCategory : Cat := Cat.of (SingleObj ℕ)

/-- The endofunctor induced by squaring natural numbers. -/
def squaring : natCategory ⟶ natCategory := (powMonoidHom (α := ℕ) 2).toFunctor.toCatHom

/-- A quintet square whose natural transformation has constant component `n`. -/
noncomputable def scalarSquare (n : ℕ) : (quintet Cat).Cell squaring squaring squaring squaring :=
  (quintet.cellEquiv squaring squaring squaring squaring).symm
    ((SingleObj.natTrans (F := squaring.toFunctor ⋙ squaring.toFunctor)
      (G := squaring.toFunctor ⋙ squaring.toFunctor)
      n (by intro a; exact Nat.mul_comm _ _)).toCatHom₂)

/-- Every component of the 2-cell defining `scalarSquare n` is `n`. -/
@[simp]
theorem scalarSquare_component (n : ℕ) (x : natCategory) :
    (quintet.cellEquiv squaring squaring squaring squaring (scalarSquare n)).toNatTrans.app x =
      n := by
  dsimp only [scalarSquare]
  erw [Equiv.apply_symm_apply]
  rfl

/-- Paste the rows of the grid with components 2, 3, 5 and 7, then paste vertically. -/
noncomputable def rows : (quintet Cat).Cell (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) := (quintet Cat).vComp
  ((quintet Cat).hComp (scalarSquare 2) (scalarSquare 3))
  ((quintet Cat).hComp (scalarSquare 5) (scalarSquare 7))

/-- The row-first grid is built using both quintet pasting operations. -/
theorem rows_def : rows = (quintet Cat).vComp
    ((quintet Cat).hComp (scalarSquare 2) (scalarSquare 3))
    ((quintet Cat).hComp (scalarSquare 5) (scalarSquare 7)) := (rfl)

/-- Paste the columns of the same grid, then paste horizontally. -/
noncomputable def columns : (quintet Cat).Cell (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) := (quintet Cat).hComp
  ((quintet Cat).vComp (scalarSquare 2) (scalarSquare 5))
  ((quintet Cat).vComp (scalarSquare 3) (scalarSquare 7))

/-- The row-first grid has component 25200. -/
theorem rows_component : (quintet.cellEquiv (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) rows).toNatTrans.app
    (SingleObj.star ℕ) = (25200 : ℕ) := by
  dsimp only [rows]
  erw [quintet.cellEquiv_vComp, quintet.cellEquiv_hComp, quintet.cellEquiv_hComp]
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
    Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
    scalarSquare_component]
  dsimp [squaring, SingleObj.mapHom, MonoidHom.toFunctor, powMonoidHom]
  norm_num [SingleObj.comp_as_mul, SingleObj.id_as_one]
  rfl

/-- The row-first and column-first grid pastings agree. -/
theorem rows_eq_columns : rows = columns := (quintet Cat).interchange _ _ _ _

/-- Squaring acts nontrivially on the morphism 2. -/
theorem squaring_ne_id : squaring ≠ 𝟙 natCategory := by
  intro h
  have hh := congrArg (fun f : natCategory ⟶ natCategory ↦
    f.toFunctor.map (X := SingleObj.star ℕ) (Y := SingleObj.star ℕ) (2 : ℕ)) h
  dsimp [squaring, MonoidHom.toFunctor, SingleObj.mapHom, powMonoidHom] at hh
  -- Read the functor equality on the endomorphism 2 in the one-object category.
  change (4 : ℕ) = 2 at hh
  norm_num at hh

/-- The square with component 2 is a nonidentity 2-cell. -/
theorem scalarSquare_two_ne_id :
    quintet.cellEquiv squaring squaring squaring squaring (scalarSquare 2) ≠
    𝟙 (squaring ≫ squaring) := by
  intro h
  have hh := congrArg (fun α : squaring ≫ squaring ⟶ squaring ≫ squaring ↦
    α.toNatTrans.app (SingleObj.star ℕ)) h
  dsimp [scalarSquare, SingleObj.natTrans, SingleObj.categoryStruct] at hh
  erw [Equiv.apply_symm_apply] at hh
  -- The component type is the endomorphism monoid ℕ, whose identity is 1.
  change (2 : ℕ) = 1 at hh
  norm_num at hh

end TauCeti.Examples.Quintet
