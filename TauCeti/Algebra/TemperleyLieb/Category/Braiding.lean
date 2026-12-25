/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal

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
    (b.braiding X Y).hom = (b'.braiding X Y).hom := by
  have h₁ (Y : TLCat R δ) : (b.braiding (of 1) Y).hom = (b'.braiding (of 1) Y).hom := by
    obtain ⟨k⟩ := Y
    induction k with
    | zero =>
      exact (@braiding_tensorUnit_right _ _ _ b (of 1)).trans
        (@braiding_tensorUnit_right _ _ _ b' (of 1)).symm
    | succ k ih =>
      refine (@BraidedCategory.braiding_tensor_right_hom _ _ _ b (of 1) (of k) (of 1)).trans
        (Eq.trans ?_ (@BraidedCategory.braiding_tensor_right_hom _ _ _ b' (of 1) (of k)
          (of 1)).symm)
      rw [ih, h]
  obtain ⟨n⟩ := X
  induction n with
  | zero =>
    exact (@braiding_tensorUnit_left _ _ _ b Y).trans
      (@braiding_tensorUnit_left _ _ _ b' Y).symm
  | succ n ih =>
    refine (@BraidedCategory.braiding_tensor_left_hom _ _ _ b (of n) (of 1) Y).trans
      (Eq.trans ?_ (@BraidedCategory.braiding_tensor_left_hom _ _ _ b' (of n) (of 1) Y).symm)
    rw [ih, h₁]

end CategoryTheory.BraidedCategory
