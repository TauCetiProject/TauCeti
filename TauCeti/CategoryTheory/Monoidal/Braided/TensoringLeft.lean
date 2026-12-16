/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.End

/-!
# Left tensoring as a monoidal functor

The braiding identifies left tensoring with right tensoring. Transporting the monoidal structure
along this natural isomorphism makes left tensoring monoidal for composition of endofunctors.

## Main results

* `CategoryTheory.MonoidalCategory.tensoringLeftMonoidal`: Left tensoring is monoidal.

## References

* Mathlib's `Mathlib.CategoryTheory.Monoidal.End` gives the right tensoring construction.
-/

public section

namespace CategoryTheory.MonoidalCategory

open BraidedCategory

attribute [local instance] endofunctorMonoidalCategory

universe v u

/-- Left tensoring in a braided monoidal category is monoidal for composition of endofunctors. -/
instance tensoringLeftMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : (tensoringLeft C).Monoidal :=
  Functor.Monoidal.transport (curriedBraidingNatIso C).symm

end CategoryTheory.MonoidalCategory
