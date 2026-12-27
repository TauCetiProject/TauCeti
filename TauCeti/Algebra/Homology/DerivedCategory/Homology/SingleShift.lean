/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Shifts of a single object in the derived category

For an object placed in degree zero, the shift by `n` has homology in degree `-n` only.
The coefficient complex at a point uses the regular module over the coefficient ring.

## Main results

* `DerivedCategory.homologyFunctor_obj_shift_singleFunctor_obj` and
  `DerivedCategory.isZero_homologyFunctor_obj_shift_singleFunctor_obj` compute the homology.
* `DerivedCategory.isZero_shift_singleFunctor_obj_iff` detects zero objects.
* `DerivedCategory.nonempty_iso_shift_singleFunctor_obj_iff` compares two shifts.
* `DerivedCategory.nonempty_iso_shift_coefficient_iff` gives the coefficient ring criterion.

## References

P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4 (2026), Definition 23.8.
-/

public section

open CategoryTheory Limits

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The shift by `n` of an object placed in degree zero has homology isomorphic to that
object in degree `-n`. -/
theorem homologyFunctor_obj_shift_singleFunctor_obj (X : C) (n : ℤ) :
    Nonempty ((homologyFunctor C (-n)).obj (((singleFunctor C 0).obj X)⟦n⟧) ≅ X) :=
  ⟨(homologyFunctor C (-n)).mapIso
    (((singleFunctors C).shiftIso n (-n) 0 (add_neg_cancel n)).app X) ≪≫
      (singleFunctorCompHomologyFunctorIso C (-n)).app X⟩

/-- All other degrees have zero homology. -/
theorem isZero_homologyFunctor_obj_shift_singleFunctor_obj (X : C) {n i : ℤ} (h : i ≠ -n) :
    IsZero ((homologyFunctor C i).obj (((singleFunctor C 0).obj X)⟦n⟧)) :=
  (isZero_homologyFunctor_obj_singleFunctor_obj X h).of_iso
    ((homologyFunctor C i).mapIso
      (((singleFunctors C).shiftIso n (-n) 0 (add_neg_cancel n)).app X))

/-- The shifted complex is zero exactly when its degree-zero input is zero. -/
theorem isZero_shift_singleFunctor_obj_iff (X : C) (n : ℤ) :
    IsZero (((singleFunctor C 0).obj X)⟦n⟧) ↔ IsZero X := by
  obtain ⟨e⟩ := homologyFunctor_obj_shift_singleFunctor_obj X n
  refine ⟨fun h ↦ ((homologyFunctor C (-n)).map_isZero h).of_iso e.symm, fun h ↦ ?_⟩
  apply isZero_of_isZero_homology
  intro i
  by_cases hi : i = -n
  · subst i
    exact h.of_iso e
  exact isZero_homologyFunctor_obj_shift_singleFunctor_obj X hi

/-- Two shifts agree up to isomorphism exactly when their indices agree or the input is zero. -/
theorem nonempty_iso_shift_singleFunctor_obj_iff (X : C) (m n : ℤ) :
    Nonempty (((singleFunctor C 0).obj X)⟦m⟧ ≅ ((singleFunctor C 0).obj X)⟦n⟧) ↔
      m = n ∨ IsZero X := by
  constructor
  · rintro ⟨e⟩
    by_cases h : m = n
    · exact Or.inl h
    obtain ⟨a⟩ := homologyFunctor_obj_shift_singleFunctor_obj X m
    have hdeg : -m ≠ -n := by omega
    have hz := isZero_homologyFunctor_obj_shift_singleFunctor_obj X hdeg
    exact Or.inr (hz.of_iso (a.symm ≪≫ (homologyFunctor C (-m)).mapIso e))
  · rintro (rfl | h)
    · exact ⟨Iso.refl _⟩
    exact ⟨((isZero_shift_singleFunctor_obj_iff X m).mpr h).iso
      ((isZero_shift_singleFunctor_obj_iff X n).mpr h)⟩

/-- The coefficient shift is unique over a nonzero ring. Over the zero ring all shifts
are isomorphic. -/
theorem nonempty_iso_shift_coefficient_iff (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (m n : ℤ) :
    Nonempty (((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦m⟧ ≅
      ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R))⟦n⟧) ↔
      m = n ∨ Subsingleton R :=
  (nonempty_iso_shift_singleFunctor_obj_iff (ModuleCat.of R R) m n).trans
    (or_congr Iff.rfl ModuleCat.isZero_iff_subsingleton)

end DerivedCategory
