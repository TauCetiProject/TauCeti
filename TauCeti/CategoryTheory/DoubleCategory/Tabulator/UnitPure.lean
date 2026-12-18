/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic

/-!
# Tabulators of loose identities in unit-pure pseudo double categories

In a unit-pure pseudo double category (`TauCeti.IsUnitPure`) the loose identity on `a` is
tabulated by `a` itself with both legs the identity (`TauCeti.looseIdTabulator`), so every
tabulator of a loose identity has equal legs (`TauCeti.Tabulator.left_eq_right_of_isUnitPure`),
which are isomorphisms.

## Main declarations

* `TauCeti.looseIdTabulator`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- In a unit-pure pseudo double category, the loose identity on `a` is tabulated by `a` with both
legs `𝟙 a` and cell `unitCell (𝟙 a)`: a cell `Cell (looseId h) (looseId a) f g` forces `f = g`
and factors through `f`. -/
@[expose, simps pt left right cell]
def looseIdTabulator [IsUnitPure D] (a : D) : Tabulator (looseId a) where
  pt := a
  left := 𝟙 a
  right := 𝟙 a
  cell := unitCell (𝟙 a)
  lift {_ f _} _ := f
  lift_left _ := Category.comp_id _
  lift_right θ := (Category.comp_id _).trans (IsUnitPure.eq_of_cell θ)
  unitCell_lift_vcomp _ := Subsingleton.elim _ _
  lift_unique _ _ hl _ _ := (Category.comp_id _).symm.trans hl

@[simp]
theorem looseIdTabulator_lift [IsUnitPure D] (a : D) {h : D} {f g : h ⟶ a}
    (θ : Cell (looseId h) (looseId a) f g) : (looseIdTabulator a).lift θ = f :=
  (rfl)

/-- In a unit-pure pseudo double category, the two legs of a tabulator of a loose identity
agree. -/
theorem Tabulator.left_eq_right_of_isUnitPure [IsUnitPure D] {a : D} (T : Tabulator (looseId a)) :
    T.left = T.right :=
  IsUnitPure.eq_of_cell T.cell

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsUnitPure D]

/-- In a unit-pure pseudo double category, the left leg of a tabulator of a loose identity is the
canonical isomorphism from its apex to the apex `a` of `looseIdTabulator a`. -/
theorem Tabulator.left_eq_uniqueUpToIso_looseIdTabulator_hom {a : D} (T : Tabulator (looseId a)) :
    T.left = (T.uniqueUpToIso (looseIdTabulator a)).hom := by
  rw [Tabulator.uniqueUpToIso_hom, looseIdTabulator_lift]

/-- In a unit-pure pseudo double category, the left leg of a tabulator of a loose identity is an
isomorphism. -/
instance Tabulator.isIso_left_of_isUnitPure {a : D} (T : Tabulator (looseId a)) :
    IsIso T.left := by
  rw [T.left_eq_uniqueUpToIso_looseIdTabulator_hom]
  exact Iso.isIso_hom _

/-- In a unit-pure pseudo double category, the right leg of a tabulator of a loose identity is an
isomorphism. -/
instance Tabulator.isIso_right_of_isUnitPure {a : D} (T : Tabulator (looseId a)) :
    IsIso T.right := by
  rw [← T.left_eq_right_of_isUnitPure]
  infer_instance

end Pseudo

end TauCeti
