/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Uniqueness of right derived functors for two classes of morphisms

A right derived functor of `F : C ⥤ H'` for a class of morphisms `W` is a left Kan extension of `F`
along a localization functor `L : C ⥤ H` for `W`. So it depends on `W` only through `L`: if `L` is a
localization functor for `W` and for `W'`, then the right derived functors of `F` for `W` and for
`W'` are the same. In particular, one for `W` and one for `W'` are isomorphic by a unique
isomorphism compatible with the units.

## Main results

* `CategoryTheory.Functor.isRightDerivedFunctor_iff_of_isLocalization`: independence of the class.
* `CategoryTheory.Functor.existsUnique_iso_of_isRightDerivedFunctor`: the unique comparison.
-/

public section

namespace CategoryTheory.Functor

variable {C H H' : Type*} [Category* C] [Category* H] [Category* H'] {F : C ⥤ H'} {L : C ⥤ H}
  (W W' : MorphismProperty C) [L.IsLocalization W] [L.IsLocalization W']

/-- If `L` is a localization functor for `W` and for `W'`, then `(RF, α)` is a right derived functor
for `W` if and only if it is one for `W'`. -/
lemma isRightDerivedFunctor_iff_of_isLocalization {RF : H ⥤ H'} (α : F ⟶ L ⋙ RF) :
    RF.IsRightDerivedFunctor α W ↔ RF.IsRightDerivedFunctor α W' := by
  rw [isRightDerivedFunctor_iff_isLeftKanExtension, isRightDerivedFunctor_iff_isLeftKanExtension]

/-- Let `L` be a localization functor for `W` and for `W'`. A right derived functor `(RF, α)` of `F`
for `W` and a right derived functor `(RF', α')` of `F` for `W'` are isomorphic by a unique
isomorphism compatible with the units `α` and `α'`. -/
theorem existsUnique_iso_of_isRightDerivedFunctor {RF RF' : H ⥤ H'} (α : F ⟶ L ⋙ RF)
    (α' : F ⟶ L ⋙ RF') [RF.IsRightDerivedFunctor α W] [RF'.IsRightDerivedFunctor α' W'] :
    ∃! e : RF ≅ RF', α ≫ whiskerLeft L e.hom = α' := by
  have := (isRightDerivedFunctor_iff_of_isLocalization W W' α').2 inferInstance
  have h : α ≫ whiskerLeft L (rightDerivedUnique RF RF' α α' W).hom = α' := by simp
  exact ⟨rightDerivedUnique RF RF' α α' W, h, fun e he ↦
    Iso.ext (rightDerived_ext RF α W _ _ _ (he.trans h.symm))⟩

end CategoryTheory.Functor
