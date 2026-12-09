/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.SingleObj

import Mathlib.Algebra.Algebra.Basic

/-!
# Linear structure on the one-object category of an algebra

A ring `A` is a preadditive category `SingleObj A` with one object. When `A` is an algebra over a
commutative semiring `R`, the scalar action of `R` on `A` makes `SingleObj A` an `R`-linear
category. At `R = ℤ` this linear structure is definitionally Mathlib's `preadditiveIntLinear`
with `Ring.toIntAlgebra`, or with `Algebra.id ℤ` when `A = ℤ`. The isomorphism
`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is additive.

## Main results

* `CategoryTheory.SingleObj.linear : Linear R (SingleObj A)`, an instance.
* The instance `(SingleObj.mulOppositeEquiv A).functor.Additive`.
-/

public section

namespace CategoryTheory.SingleObj

/-- The ring of endomorphisms of the unique object of `SingleObj A` is canonically `A`. -/
def toEndRingEquiv (A : Type*) [Ring A] : A ≃+* End (star A) where
  __ := toEnd A
  -- The hom groups of `SingleObj A` use addition in `A`, and `End` inherits that addition.
  map_add' _ _ := rfl

/-- A ring element is sent to the endomorphism with that element as its underlying arrow. -/
@[simp]
theorem toEndRingEquiv_apply (A : Type*) [Ring A] (a : A) : toEndRingEquiv A a = End.of a :=
  (rfl)

/-- The inverse ring equivalence takes the underlying arrow of an endomorphism. -/
@[simp]
theorem toEndRingEquiv_symm_apply (A : Type*) [Ring A] (f : End (star A)) :
    (toEndRingEquiv A).symm f = f.asHom :=
  (rfl)

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- **`SingleObj A` is `R`-linear** for an `R`-algebra `A`, with the scalar action on `A`. At
`R = ℤ` it is definitionally `preadditiveIntLinear` with `Ring.toIntAlgebra`, or with
`Algebra.id ℤ` when `A = ℤ`. -/
instance linear : Linear R (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module R A)
  smul_comp _ _ _ r f g := Algebra.mul_smul_comm (A := A) r g f
  comp_smul _ _ _ f r g := Algebra.smul_mul_assoc (A := A) r g f

/-- At `R = ℤ`, with the canonical algebra `Ring.toIntAlgebra`, `linear ℤ A` is Mathlib's
`preadditiveIntLinear` up to reducible and instance unfolding, so the two instances do not form a
non-definitional diamond. -/
example : Linear.preadditiveIntLinear (C := SingleObj A) = linear ℤ A := by
  with_reducible_and_instances rfl

/-- The same holds for `A = ℤ` with the algebra `Algebra.id ℤ`. -/
example : Linear.preadditiveIntLinear (C := SingleObj ℤ) = @linear ℤ ℤ _ _ (Algebra.id ℤ) := by
  with_reducible_and_instances rfl

/-- The isomorphism
`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is additive. -/
instance : (mulOppositeEquiv A).functor.Additive where
  map_add {_ _ f g} := by
    simp only [mulOppositeEquiv_functor_map]
    rfl

end CategoryTheory.SingleObj
