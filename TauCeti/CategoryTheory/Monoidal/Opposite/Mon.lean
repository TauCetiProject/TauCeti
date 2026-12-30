/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Monoid objects in the monoidal opposite

Mathlib makes `mop A` a monoid object of `Cᴹᵒᵖ` for every monoid object `A` of `C`. This file
identifies its unit and multiplication with those of `A`, and shows that `mop A` is commutative if
`A` is, for the reverse of the braiding of `Cᴹᵒᵖ`.

This is separate from `TauCeti.CategoryTheory.Monoidal.Mon` so that general facts about monoid
objects do not import the monoid structure on `mop A`, whose Mathlib file declares the root
namespace `MonObj` and so makes `open MonObj` ambiguous in files that import it.

## Main statements

* `CategoryTheory.MonObj.unmop_one_mop`, `CategoryTheory.MonObj.unmop_mul_mop`: the unit and the
  multiplication of `mop A` are those of `A`.
* `CategoryTheory.IsCommMonObj.mop_reverseBraiding`: a commutative monoid object is commutative in
  the monoidal opposite with the reverse braiding.
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite

universe v u

namespace CategoryTheory.MonObj

open scoped CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The unit of `mop A` is the unit of `A`. -/
@[simp]
theorem unmop_one_mop : (η[mop A]).unmop = η[A] :=
  (rfl)

/-- The multiplication of `mop A` is the multiplication of `A`. Here the source of `μ[mop A]` is
written as `mop A ⊗ mop A`, whereas in Mathlib's `MonObj.mopMonObj_mul_unmop` it is `mop (A ⊗ A)`,
so that `simp` does not apply that lemma to `μ[mop A]`. -/
@[simp]
theorem unmop_mul_mop : (μ[mop A]).unmop = μ[A] :=
  (rfl)

end CategoryTheory.MonObj

namespace CategoryTheory.IsCommMonObj

/-- If `A` is a commutative monoid object, then `mop A` is commutative for the reverse of the
braiding of `Cᴹᵒᵖ`. -/
theorem mop_reverseBraiding {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] [IsCommMonObj A] :
    letI := reverseBraiding Cᴹᵒᵖ
    IsCommMonObj (mop A) :=
  letI := reverseBraiding Cᴹᵒᵖ
  ⟨Quiver.Hom.unmop_inj (IsCommMonObj.mul_comm' A)⟩

end CategoryTheory.IsCommMonObj
