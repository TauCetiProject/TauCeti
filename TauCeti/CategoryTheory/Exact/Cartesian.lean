/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import TauCeti.CategoryTheory.Exact.ExactStructure
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Conflations and a cartesian monoidal structure

On an additive category the tensor product `X ⊗ Y` of a cartesian monoidal structure is the direct
sum of `X` and `Y`. For every exact structure its projections are deflations, and adding an object
`X` to the first two terms of a conflation `A ↣ B ↠ Z` gives a conflation `X ⊗ A ↣ X ⊗ B ↠ Z` with
the same quotient.

The corresponding results for the chosen biproduct `⊞` are in
`TauCeti.CategoryTheory.Exact.Biproduct` and `TauCeti.CategoryTheory.Exact.Split`. This is not the
setting of `TauCeti.ExactStructure.IsMonoidal`, where the tensor product is additive in each
variable.

## Main results

* `TauCeti.ExactStructure.isDeflation_fst` and `TauCeti.ExactStructure.isDeflation_snd`: the
  projections are deflations.
* `TauCeti.ExactStructure.isInflation_whiskerLeft` and
  `TauCeti.ExactStructure.isInflation_whiskerRight`: adding an object preserves inflations.
* `TauCeti.ExactStructure.conflation_whiskerLeft_snd` and
  `TauCeti.ExactStructure.conflation_whiskerRight_fst`: direct sum of an object with the first two
  terms of a conflation.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [CartesianMonoidalCategory C] (E : ExactStructure C)

/-- For a cartesian monoidal structure, the second projection is a deflation. -/
theorem isDeflation_snd (X Y : C) : E.IsDeflation (snd X Y) :=
  E.isDeflation_g (S := ShortComplex.mk (lift (𝟙 X) 0) (snd X Y) (by simp))
    (E.conflation_of_splitting
      { r := fst X Y
        s := lift 0 (𝟙 Y)
        id := by ext <;> simp [Preadditive.add_comp] })

/-- For a cartesian monoidal structure, the first projection is a deflation. -/
theorem isDeflation_fst (X Y : C) : E.IsDeflation (fst X Y) :=
  E.isDeflation_g (S := ShortComplex.mk (lift 0 (𝟙 Y)) (fst X Y) (by simp))
    (E.conflation_of_splitting
      { r := snd X Y
        s := lift (𝟙 X) 0
        id := by ext <;> simp [Preadditive.add_comp] })

/-- For a cartesian monoidal structure, adding an object on the left preserves inflations. -/
theorem isInflation_whiskerLeft (X : C) {A B : C} {i : A ⟶ B} (hi : E.IsInflation i) :
    E.IsInflation (X ◁ i) :=
  E.isInflation_of_isPullback (isPullback_snd_whiskerLeft X i).flip hi (E.isDeflation_snd X B)

/-- For a cartesian monoidal structure, adding an object on the right preserves inflations. -/
theorem isInflation_whiskerRight {A B : C} {i : A ⟶ B} (hi : E.IsInflation i) (X : C) :
    E.IsInflation (i ▷ X) :=
  E.isInflation_of_isPullback (isPullback_fst_whiskerRight i X).flip hi (E.isDeflation_fst B X)

/-- For a cartesian monoidal structure, adding an object `X` to the first two terms of a conflation
`A ↣ B ↠ Z` gives a conflation `X ⊗ A ↣ X ⊗ B ↠ Z`. -/
theorem conflation_whiskerLeft_snd (X : C) {S : ShortComplex C} (hS : E.Conflation S) :
    E.Conflation (ShortComplex.mk (X ◁ S.f) (snd X S.X₂ ≫ S.g) (by simp)) := by
  obtain ⟨K, k, hk, hK⟩ := (E.isDeflation_iff _).1 (E.isDeflation_snd X S.X₂)
  exact E.conflation_comp_of_isPullback hS hK (isPullback_snd_whiskerLeft X S.f).flip

/-- For a cartesian monoidal structure, adding an object `X` to the first two terms of a conflation
`A ↣ B ↠ Z` on the right gives a conflation `A ⊗ X ↣ B ⊗ X ↠ Z`. -/
theorem conflation_whiskerRight_fst {S : ShortComplex C} (hS : E.Conflation S) (X : C) :
    E.Conflation (ShortComplex.mk (S.f ▷ X) (fst S.X₂ X ≫ S.g) (by simp)) := by
  obtain ⟨K, k, hk, hK⟩ := (E.isDeflation_iff _).1 (E.isDeflation_fst S.X₂ X)
  exact E.conflation_comp_of_isPullback hS hK (isPullback_fst_whiskerRight S.f X).flip

end TauCeti.ExactStructure
