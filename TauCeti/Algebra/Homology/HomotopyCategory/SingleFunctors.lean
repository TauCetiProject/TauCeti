/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# The single functors of the homotopy category

Let `C` be a preadditive category with a zero object. In the homotopy category of cochain complexes
over `C`, the objects placed in a fixed degree `n` form a full subcategory equivalent to `C`:
`HomotopyCategory.singleFunctor C n` is fully faithful. There are no nonzero morphisms between
objects placed in different degrees.

## Main results

* The instances `(HomotopyCategory.singleFunctor C n).Full` and
  `(HomotopyCategory.singleFunctor C n).Faithful`.
* `HomotopyCategory.singleFunctor_hom_eq_zero`: morphisms in the homotopy category between objects
  placed in different degrees vanish.
* `HomotopyCategory.singleFunctor_hom_shift_eq_zero`: the same for a shift of the target.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HomotopyCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

instance (n : ℤ) : (singleFunctor C n).Full :=
  .of_iso (singleFunctorPostcompQuotientIso C n).symm

instance (n : ℤ) : (singleFunctor C n).Faithful :=
  have : (CochainComplex.singleFunctor C n ⋙ quotient C (.up ℤ)).Faithful :=
    { map_injective {X Y} f g h := by
        apply (CochainComplex.singleFunctor C n).map_injective
        apply HomologicalComplex.from_single_hom_ext
        -- The differentials of single complexes vanish, so homotopic maps between them are equal.
        simpa using (homotopyOfEq _ _ h).comm n }
  .of_iso (singleFunctorPostcompQuotientIso C n).symm

/-- In the homotopy category, morphisms between objects placed in different degrees vanish. -/
theorem singleFunctor_hom_eq_zero {p q : ℤ} (hpq : p ≠ q) {X Y : C}
    (f : (singleFunctor C p).obj X ⟶ (singleFunctor C q).obj Y) : f = 0 := by
  let eX := (singleFunctorPostcompQuotientIso C p).app X
  let eY := (singleFunctorPostcompQuotientIso C q).app Y
  obtain ⟨g, hg⟩ := (quotient C (.up ℤ)).map_surjective (eX.inv ≫ f ≫ eY.hom)
  have hg₀ : g = 0 := HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hpq).eq_of_tgt _ _)
  rw [← cancel_epi eX.inv, ← cancel_mono eY.hom, Category.assoc, ← hg, hg₀, Functor.map_zero,
    comp_zero, zero_comp]

/-- In the homotopy category, morphisms from an object placed in degree `p` to the shift by `i` of
an object placed in degree `q` vanish unless `p + i = q`. -/
theorem singleFunctor_hom_shift_eq_zero {p q i : ℤ} (h : p + i ≠ q) {X Y : C}
    (f : (singleFunctor C p).obj X ⟶ ((singleFunctor C q).obj Y)⟦i⟧) : f = 0 := by
  rw [← cancel_mono (((singleFunctors C).shiftIso i (q - i) q (by lia)).hom.app Y), zero_comp]
  exact singleFunctor_hom_eq_zero (by lia) _

end HomotopyCategory
