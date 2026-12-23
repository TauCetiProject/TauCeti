/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# The single functors of cochain complexes and of the homotopy category

For an additive functor `F : C ⥤ D`, Mathlib's `HomologicalComplex.singleMapHomologicalComplex`
identifies the termwise image of the complex `X[a]` concentrated in degree `a` with `(F X)[a]`.
This file shows that this comparison is compatible with the identifications
`(CochainComplex.singleFunctors C).shiftIso n a a' : X[a'][n] ≅ X[a]` for `n + a = a'`, and with
the commutation of `F` with the shift.

In the homotopy category, the objects placed in a fixed degree `n` form a full subcategory
equivalent to `C`: `HomotopyCategory.singleFunctor C n` is fully faithful. There are no nonzero
morphisms between objects placed in different degrees.

## Main results

* `CochainComplex.singleMapHomologicalComplex_inv_app_comp_shiftIso`: the comparison of single
  complexes commutes with the shift identifications.
* The instances `(HomotopyCategory.singleFunctor C n).Full` and
  `(HomotopyCategory.singleFunctor C n).Faithful`.
* `HomotopyCategory.singleFunctor_hom_eq_zero`: morphisms in the homotopy category between objects
  placed in different degrees vanish.
-/

public section

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace CochainComplex

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]

/-- **The comparison of single complexes commutes with shifts**: for `n + a = a'`, comparing
`F (X[a'])` with `(F X)[a']` and shifting by `n` agrees with identifying `X[a'][n] ≅ X[a]`,
comparing `F (X[a])` with `(F X)[a]`, and commuting `F` with the shift. -/
@[reassoc]
theorem singleMapHomologicalComplex_inv_app_comp_shiftIso (n a a' : ℤ) (h : n + a = a')
    (X : C) :
    (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a).inv.app X ≫
        (F.mapHomologicalComplex (.up ℤ)).map
          (((singleFunctors C).shiftIso n a a' h).inv.app X) ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app _ =
      ((singleFunctors D).shiftIso n a a' h).inv.app (F.obj X) ≫
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a').inv.app X)⟦n⟧' := by
  apply HomologicalComplex.from_single_hom_ext
  have h' : a + n = a' := by omega
  simp [singleFunctors, HomologicalComplex.singleMapHomologicalComplex, eqToHom_map, h']

end CochainComplex

namespace HomotopyCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

instance (n : ℤ) : (singleFunctor C n).Full :=
  inferInstanceAs (CochainComplex.singleFunctor C n ⋙ quotient C (.up ℤ)).Full

instance (n : ℤ) : (singleFunctor C n).Faithful where
  map_injective {X Y} f g h := by
    apply (CochainComplex.singleFunctor C n).map_injective
    apply HomologicalComplex.from_single_hom_ext
    -- The differentials of single complexes vanish, so homotopic maps between them are equal.
    simpa using (homotopyOfEq _ _ h).comm n

/-- In the homotopy category, morphisms between objects placed in different degrees vanish. -/
theorem singleFunctor_hom_eq_zero {p q : ℤ} (hpq : p ≠ q) {X Y : C}
    (f : (singleFunctor C p).obj X ⟶ (singleFunctor C q).obj Y) : f = 0 := by
  obtain ⟨f, rfl⟩ := (quotient C (.up ℤ)).map_surjective
    (X := (CochainComplex.singleFunctor C p).obj X)
    (Y := (CochainComplex.singleFunctor C q).obj Y) f
  have hf : f = 0 := HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hpq).eq_of_tgt _ _)
  rw [hf]
  exact (quotient C (.up ℤ)).map_zero _ _

end HomotopyCategory
