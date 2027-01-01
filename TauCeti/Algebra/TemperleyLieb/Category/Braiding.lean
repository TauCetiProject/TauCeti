/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
import TauCeti.Algebra.TemperleyLieb.Category.TensorPow
import TauCeti.CategoryTheory.Monoidal.Braided.Generators

/-!
# Braidings of the Temperley–Lieb category

The object `of n` of the Temperley–Lieb category is the `n`-fold tensor power of `of 1`, so a
braiding is determined by its value on two strands
(`CategoryTheory.BraidedCategory.tlCat_braiding_hom_ext`).
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.TLCat

universe u

namespace CategoryTheory.BraidedCategory

variable {R : Type u} [CommRing R] {δ : R}

/-- **A braiding of the Temperley–Lieb category is determined by its value on two strands.** -/
theorem tlCat_braiding_hom_ext (b b' : BraidedCategory (TLCat R δ))
    (h : (b.braiding (of 1) (of 1)).hom = (b'.braiding (of 1) (of 1)).hom) (X Y : TLCat R δ) :
    (b.braiding X Y).hom = (b'.braiding X Y).hom :=
  congrArg (fun β : BraidedCategory (TLCat R δ) ↦ (β.braiding X Y).hom) <|
    ext_of_generators exists_retract_projectObj exists_retract_projectObj fun _ _ ↦ Iso.ext h

end CategoryTheory.BraidedCategory
