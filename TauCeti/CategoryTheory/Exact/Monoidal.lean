/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Exact structures with a biexact tensor product

An exact structure `E` on a monoidal additive category `C` is *monoidal* when the tensor product is
biexact: for every object `X`, tensoring on the left with `X` and tensoring on the right with `X`
carry `E`-conflations to `E`-conflations. This is the hypothesis under which the tensor product
descends to a multiplication on the exact Grothendieck group, as split short exact sequences
always do on split `K₀`.

The motivating instance is the canonical exact structure on the abelian category of
finite-dimensional representations of a monoid over a field: the tensor product over a field is
exact in each variable, while short exact sequences of representations need not split.

The direct sum is not biexact in this sense, since `X ⊞ -` is not additive. For a cartesian monoidal
structure, whose tensor product is the direct sum, adding `X` to the first two terms of a conflation
`A ↣ B ↠ Z` gives a conflation `X ⊗ A ↣ X ⊗ B ↠ Z` with the same quotient.

## Main definitions

* `TauCeti.ExactStructure.IsMonoidal`: the tensor product of `C` is biexact for `E`.
* `TauCeti.ExactStructure.isMonoidal_of_preserves_reflects`: transfer of tensor biexactness
  along a strong monoidal additive functor preserving and reflecting conflations.

## Main results

* `TauCeti.ExactStructure.conflation_whiskerLeft_snd` and
  `TauCeti.ExactStructure.conflation_whiskerRight_fst`: direct sum of an object with the first two
  terms of a conflation, for a cartesian monoidal structure.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69, Section 5, for
  exact functors between exact categories.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u v' u'

namespace ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- An exact structure on a monoidal additive category is **monoidal** when its tensor product is
biexact: tensoring on either side with a fixed object is a conflation-exact functor. -/
class IsMonoidal (E : ExactStructure C) : Prop where
  /-- Tensoring on the left with a fixed object carries conflations to conflations. -/
  isConflationExact_tensorLeft (X : C) : E.IsConflationExact E (tensorLeft X)
  /-- Tensoring on the right with a fixed object carries conflations to conflations. -/
  isConflationExact_tensorRight (X : C) : E.IsConflationExact E (tensorRight X)

/-- A strong monoidal additive functor preserving and reflecting conflations transfers
biexactness of the tensor product from its target to its source. -/
theorem isMonoidal_of_preserves_reflects
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] [MonoidalCategory D] [MonoidalPreadditive D]
    (E : ExactStructure C) (E' : ExactStructure D) (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (hF : E.IsConflationExact E' F) (hR : E.ReflectsConflations E' F)
    [E'.IsMonoidal] : E.IsMonoidal where
  isConflationExact_tensorLeft X :=
    { map_conflation := fun {S} hS ↦ by
        apply hR.reflects_conflation
        have h := ((hF.comp (IsMonoidal.isConflationExact_tensorLeft (E := E')
          (F.obj X))).of_iso (Functor.Monoidal.commTensorLeft F X)).map_conflation hS
        simpa only [ShortComplex.map_comp] using h }
  isConflationExact_tensorRight X :=
    { map_conflation := fun {S} hS ↦ by
        apply hR.reflects_conflation
        have h := ((hF.comp (IsMonoidal.isConflationExact_tensorRight (E := E')
          (F.obj X))).of_iso (Functor.Monoidal.commTensorRight F X)).map_conflation hS
        simpa only [ShortComplex.map_comp] using h }

section Cartesian

open CartesianMonoidalCategory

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

end Cartesian

end ExactStructure

end TauCeti
