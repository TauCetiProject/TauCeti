/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import TauCeti.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Short exact sequences of bicartesian squares

The short complex of a bicartesian square in an abelian category is short exact. Its first map
is the difference of the two maps out of the initial corner and its second map is the sum of
the two maps into the final corner. The short complex commutes with additive functors.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Preadditive C] in
/-- An additive functor carries the short complex of a commutative square to the short complex
of its image square. -/
noncomputable def CommSq.mapShortComplexIso {D : Type*} [Category* D] [Preadditive D]
    {P B T Z : C} {a : P ⟶ B} {b : P ⟶ T} {c : B ⟶ Z} {d : T ⟶ Z}
    [HasBinaryBiproduct B T] (sq : CommSq a b c d)
    (F : C ⥤ D) [F.Additive] [HasBinaryBiproduct (F.obj B) (F.obj T)] :
    sq.shortComplex.map F ≅ (F.map_commSq sq).shortComplex :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  ShortComplex.isoMk (Iso.refl _) (F.mapBiprod _ _) (Iso.refl _)
    (by
      simpa only [CommSq.shortComplex_f, ShortComplex.map_f, Iso.refl_hom, Category.id_comp,
        Functor.map_neg] using (biprod.map_lift_mapBiprod F B T a (-b)).symm)
    (by
      simpa only [CommSq.shortComplex_g, ShortComplex.map_g, Iso.refl_hom, Category.comp_id]
        using biprod.mapBiprod_hom_desc F B T c d)

/-- The short complex of a bicartesian square in an abelian category is short exact. -/
theorem BicartesianSq.shortExact_shortComplex {C : Type*} [Category* C] [Abelian C]
    {P B T Z : C} {a : P ⟶ B} {b : P ⟶ T} {c : B ⟶ Z} {d : T ⟶ Z}
    (sq : BicartesianSq a b c d) : sq.toIsPushout.shortComplex.ShortExact where
  exact := sq.toIsPushout.exact_shortComplex
  mono_f :=
    ((ShortComplex.exact_and_mono_f_iff_of_iso
      sq.toIsPushout.toCommSq.shortComplexIsoShortComplex').2
      ⟨sq.toIsPullback.exact_shortComplex', sq.toIsPullback.mono_shortComplex'_f⟩).2
  epi_g := sq.toIsPushout.epi_shortComplex_g

end CategoryTheory
