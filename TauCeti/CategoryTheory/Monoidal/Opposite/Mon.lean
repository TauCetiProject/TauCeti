/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Commutative monoid objects in the monoidal opposite

Mathlib makes `mop A` a monoid object of `Cᴹᵒᵖ` for every monoid object `A` of `C`. This file shows
that `mop A` is commutative if `A` is, for the reverse of the braiding of `Cᴹᵒᵖ`.

This is separate from `TauCeti.CategoryTheory.Monoidal.Mon` so that general facts about monoid
objects do not import the monoid structure on `mop A`, whose Mathlib file declares the root
namespace `MonObj` and so makes `open MonObj` ambiguous in files that import it.

## Main statements

* `CategoryTheory.IsCommMonObj.mop_reverseBraiding`: a commutative monoid object is commutative in
  the monoidal opposite with the reverse braiding.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace CategoryTheory.IsCommMonObj

universe v u

/-- If `A` is a commutative monoid object, then `mop A` is commutative for the reverse of the
braiding of `Cᴹᵒᵖ`. -/
theorem mop_reverseBraiding {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] :
    letI := reverseBraiding Cᴹᵒᵖ
    IsCommMonObj (mop A) :=
  letI := reverseBraiding Cᴹᵒᵖ
  ⟨Quiver.Hom.unmop_inj (IsCommMonObj.mul_comm' A)⟩

end CategoryTheory.IsCommMonObj
