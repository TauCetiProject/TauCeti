/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic

/-!
# Short exact sequences of bicartesian squares

The short complex of a bicartesian square in an abelian category is short exact. Its first map
is the difference of the two maps out of the initial corner and its second map is the sum of
the two maps into the final corner. The same holds for a pushout square whose top map is a
monomorphism.
-/

public section

namespace CategoryTheory

open Limits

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

/-- The short complex of a pushout square in an abelian category is short exact if the top map of
the square is a monomorphism. -/
theorem IsPushout.shortExact_shortComplex {C : Type*} [Category* C] [Abelian C]
    {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] : sq.shortComplex.ShortExact where
  exact := sq.exact_shortComplex
  mono_f := mono_of_mono_fac (biprod.lift_fst t (-l))
  epi_g := sq.epi_shortComplex_g

end CategoryTheory
