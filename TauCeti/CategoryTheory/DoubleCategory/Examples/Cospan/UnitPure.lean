/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Cospan.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure

/-!
# The double category of cospans is unit-pure

A cell of `TauCeti.CospanDbl C` from the identity cospan on `a` to the identity cospan on `b` with
frames `f` and `g` is a morphism `a ⟶ b` of apexes whose composites with the identity legs are `f`
and `g`. It is therefore equal to both `f` and `g`, so the frames agree and the cell is the unit
cell of `f`. Hence `CospanDbl C` is unit-pure, i.e. its loose-unit functor is full
(`TauCeti.CospanDbl.full_unit`).

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Example 4.3.9.
-/

public section

universe u v

namespace TauCeti.CospanDbl

open CategoryTheory Limits PseudoDoubleCategoryStruct

variable {C : Type u} [Category.{v} C] [HasPushouts C]

/-- The double category of cospans in a category with pushouts is unit-pure: its loose-unit functor
is full. -/
instance full_unit : (PseudoDoubleCategory.unit (CospanDbl C)).Full := by
  refine full_unit_iff.mpr ⟨fun {_ _ _ _} α => ?_, fun {_ _ _} α => ?_⟩
  · have hl := α.left_hom
    have hr := α.right_hom
    simp only [looseId_left, looseId_right, Category.comp_id, Category.id_comp] at hl hr
    exact InducedCategory.hom_ext (hl.symm.trans hr)
  · ext
    simpa using α.left_hom

end TauCeti.CospanDbl
