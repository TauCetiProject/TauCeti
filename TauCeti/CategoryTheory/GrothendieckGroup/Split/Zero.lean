/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split
import Mathlib.Algebra.Group.PUnit

/-!
# Split `K₀` of a category with only zero objects

If every object of a preadditive category is a zero object, for instance if the category is linear
over the zero ring, then its split Grothendieck group is trivial.

## Main results

* `TauCeti.SplitK0.subsingleton_of_forall_isZero`: split `K₀` is trivial if every object is zero.
-/

public section

namespace TauCeti.SplitK0

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- If every object of `C` is a zero object, the split Grothendieck group of `C` is trivial. -/
theorem subsingleton_of_forall_isZero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] [EssentiallySmall.{w} C] (h : ∀ X : C, IsZero X) :
    Subsingleton (SplitK0.{w} C) :=
  -- The zero map from the trivial group is surjective, because every class is zero.
  (surjective_of_forall_of_mem_range (f := (0 : PUnit.{1} →+ SplitK0.{w} C)) fun X ↦ by
    rw [of_eq_zero_of_isZero (h X)]
    exact zero_mem _).subsingleton

end TauCeti.SplitK0
