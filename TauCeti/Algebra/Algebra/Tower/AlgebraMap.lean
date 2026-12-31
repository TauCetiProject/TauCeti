/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower

/-!
# The image of the base of a tower of algebras

In a tower `R → S → A`, the image of `R` in `A` lies in the image of `S`. So a property of all
elements of the image of `S` holds on the image of `R`, and an element of `R` which vanishes in `S`
vanishes in `A`.

## Main results

* `IsScalarTower.forall_algebraMap`: a property of the image of `S` holds on the image of `R`.
* `IsScalarTower.algebraMap_eq_zero`: if `r = 0` in `S`, then `r = 0` in `A`.
-/

public section

namespace IsScalarTower

variable {R : Type*} (S : Type*) (A : Type*) [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

variable {S A} in
/-- In a tower `R → S → A`, a property which holds on the image of `S` in `A` holds on the image of
`R`. -/
theorem forall_algebraMap {P : A → Prop} (h : ∀ s : S, P (algebraMap S A s)) (r : R) :
    P (algebraMap R A r) := by
  rw [algebraMap_apply R S A]
  exact h _

/-- In a tower `R → S → A`, an element of `R` which vanishes in `S` vanishes in `A`. -/
theorem algebraMap_eq_zero {r : R} (h : algebraMap R S r = 0) : algebraMap R A r = 0 := by
  rw [algebraMap_apply R S A, h, map_zero]

end IsScalarTower
