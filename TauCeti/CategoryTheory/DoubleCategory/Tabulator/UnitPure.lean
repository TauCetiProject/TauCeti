/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic

/-!
# Tabulators of loose identities in unit-pure double categories

In a unit-pure pseudo double category `D` (one with `(PseudoDoubleCategory.unit D).Full`), each
loose identity `looseId a` is tabulated by `a` itself with identity legs and the identity cell
(`TauCeti.looseIdTabulator`): a cell `Cell (looseId h) (looseId a) f g` forces `f = g` and so
factors through `a` along `f`.

## Main declarations

* `TauCeti.looseIdTabulator`: the tabulator of a loose identity.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7 and Remark 4.3.8.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Tabulators of loose identities -/

section Tabulator

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category the loose identity on `a` is tabulated by `a` itself,
with both legs the identity and the identity cell as tabulating cell: a cell
`Cell (looseId h) (looseId a) f g` forces `f = g` and factors through `a` along `f`. -/
-- Exposed so that the apex and the legs of `looseIdTabulator a` reduce to `a` and `𝟙 a`, which the
-- statements of the `looseIdTabulator_cell` and `looseIdTabulator_lift` lemmas below require.
@[expose]
def looseIdTabulator (a : D) : Tabulator (looseId a) where
  pt := a
  left := 𝟙 a
  right := 𝟙 a
  cell := cellId (looseId a)
  lift {_ f _} _ := f
  lift_left _ := Category.comp_id _
  lift_right θ := (Category.comp_id _).trans (eq_of_cell_looseId θ)
  unitCell_lift_vcomp _ := Subsingleton.elim _ _
  lift_unique _ u hl _ _ := (Category.comp_id u).symm.trans hl

@[simp]
theorem looseIdTabulator_pt (a : D) : (looseIdTabulator a).pt = a := (rfl)

@[simp]
theorem looseIdTabulator_left (a : D) : (looseIdTabulator a).left = 𝟙 a := (rfl)

@[simp]
theorem looseIdTabulator_right (a : D) : (looseIdTabulator a).right = 𝟙 a := (rfl)

@[simp]
theorem looseIdTabulator_cell (a : D) : (looseIdTabulator a).cell = cellId (looseId a) := (rfl)

@[simp]
theorem looseIdTabulator_lift (a : D) {h : D} {f g : h ⟶ a}
    (θ : Cell (looseId h) (looseId a) f g) : (looseIdTabulator a).lift θ = f := (rfl)

end Tabulator

end TauCeti
