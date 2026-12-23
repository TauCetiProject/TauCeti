/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Idempotents.Basic
import TauCeti.CategoryTheory.Preadditive.EilenbergSwindle
import TauCeti.CategoryTheory.Triangulated.FullSubcategory
import TauCeti.CategoryTheory.Triangulated.Karoubi.Basic

/-!
# Idempotents split in a pretriangulated category with countable coproducts

A pretriangulated category `C` with countable coproducts is idempotent complete. The idempotent
completion `Karoubi C` is pretriangulated and the embedding `C ⥤ Karoubi C` is triangulated and
preserves coproducts. Every object `X` of `Karoubi C` is a retract of an object `Y` of `C`, so by
the Eilenberg swindle `X ⊞ Y^(ℕ) ≅ Y^(ℕ)` in `Karoubi C`. Two of the three vertices of the split
triangle on `X` and `Y^(ℕ)` then come from `C`, hence so does the third, which is `X`.

This applies to the derived categories of abelian categories with enough K-injectives and countable
coproducts, and through `CategoryTheory.ObjectProperty.isIdempotentComplete_fullSubcategory` to
their subcategories closed under retracts.

## Main results

* `CategoryTheory.Pretriangulated.isIdempotentComplete_of_hasCoproductsOfShape_nat`: a
  pretriangulated category with countable coproducts is idempotent complete.

## References

* A. Neeman, *Triangulated categories*, Annals of Mathematics Studies 148, Princeton University
  Press (2001), Proposition 1.6.8.
* [Stacks Project, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW).
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits Idempotents

variable (C : Type*) [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Idempotents split in a pretriangulated category with countable coproducts.** -/
theorem isIdempotentComplete_of_hasCoproductsOfShape_nat [HasCoproductsOfShape ℕ C] :
    IsIdempotentComplete C := by
  suffices (toKaroubi C).EssSurj by
    have : (toKaroubi C).IsEquivalence := {}
    exact (isIdempotentComplete_iff_of_equivalence (toKaroubi C).asEquivalence).2 inferInstance
  refine ⟨fun X ↦ ?_⟩
  -- The coproduct of copies of `X.X` in `C` is also their coproduct in `Karoubi C`.
  let Y : ℕ → C := fun _ ↦ X.X
  have : HasCoproduct fun n ↦ (toKaroubi C).obj (Y n) :=
    ⟨_, isColimitCofanMkObjOfIsColimit (toKaroubi C) _ _ (coproductIsCoproduct Y)⟩
  have hY : (toKaroubi C).essImage (∐ fun _ : ℕ ↦ (toKaroubi C).obj X.X) :=
    ⟨∐ Y, ⟨PreservesCoproduct.iso (toKaroubi C) Y⟩⟩
  exact (toKaroubi C).essImage.prop_left_of_biprod
    ((toKaroubi C).essImage.prop_of_iso X.retract.biprodSigmaIso.symm hY) hY

end CategoryTheory.Pretriangulated
