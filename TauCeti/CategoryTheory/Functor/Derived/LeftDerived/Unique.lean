/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Uniqueness of left derived functors for two classes of morphisms

A left derived functor of `F : C ⥤ H'` for a class of morphisms `W` is a right Kan extension of `F`
along a localization functor `L : C ⥤ H` for `W`. So it depends on `W` only through `L`: if `L` is a
localization functor for `W` and for `W'`, then the left derived functors of `F` for `W` and for
`W'` are the same. In particular, one for `W` and one for `W'` are isomorphic by a unique
isomorphism compatible with the counits.

## Main results

* `CategoryTheory.Functor.isLeftDerivedFunctor_iff_of_isLocalization`: independence of the class.
* `CategoryTheory.Functor.existsUnique_iso_of_isLeftDerivedFunctor`: the unique comparison.
-/

public section

namespace CategoryTheory.Functor

variable {C H H' : Type*} [Category* C] [Category* H] [Category* H'] {F : C ⥤ H'} {L : C ⥤ H}
  (W W' : MorphismProperty C) [L.IsLocalization W] [L.IsLocalization W']

/-- If `L` is a localization functor for `W` and for `W'`, then `(LF, α)` is a left derived functor
for `W` if and only if it is one for `W'`. -/
lemma isLeftDerivedFunctor_iff_of_isLocalization {LF : H ⥤ H'} (α : L ⋙ LF ⟶ F) :
    LF.IsLeftDerivedFunctor α W ↔ LF.IsLeftDerivedFunctor α W' := by
  rw [isLeftDerivedFunctor_iff_isRightKanExtension, isLeftDerivedFunctor_iff_isRightKanExtension]

/-- Let `L` be a localization functor for `W` and for `W'`. A left derived functor `(LF, α)` of `F`
for `W` and a left derived functor `(LF', α')` of `F` for `W'` are isomorphic by a unique
isomorphism compatible with the counits `α` and `α'`. -/
theorem existsUnique_iso_of_isLeftDerivedFunctor {LF LF' : H ⥤ H'} (α : L ⋙ LF ⟶ F)
    (α' : L ⋙ LF' ⟶ F) [LF.IsLeftDerivedFunctor α W] [LF'.IsLeftDerivedFunctor α' W'] :
    ∃! e : LF ≅ LF', whiskerLeft L e.hom ≫ α' = α := by
  have := (isLeftDerivedFunctor_iff_of_isLocalization W W' α').2 inferInstance
  have h : whiskerLeft L (leftDerivedUnique LF' LF α α' W).hom ≫ α' = α := by simp
  exact ⟨leftDerivedUnique LF' LF α α' W, h, fun e he ↦
    Iso.ext (leftDerived_ext LF' α' W _ _ _ (he.trans h.symm))⟩

end CategoryTheory.Functor
