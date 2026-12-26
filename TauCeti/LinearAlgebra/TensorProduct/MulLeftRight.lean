/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Scalar extension of two-sided multiplication

For an `R`-algebra `A`, not necessarily unital or associative, and a commutative `R`-algebra `S`,
the scalar extension to `S` of the map `x ↦ e * x * f` on `A` is two-sided multiplication by
`1 ⊗ e` and `1 ⊗ f` on `S ⊗[R] A`.

## Main results

* `LinearMap.baseChange_mulLeftRight`: the scalar extension of `LinearMap.mulLeftRight R (e, f)`.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The scalar extension of `x ↦ e * x * f` is two-sided multiplication by `1 ⊗ e` and `1 ⊗ f`. -/
@[simp]
theorem baseChange_mulLeftRight (e f : A) :
    (mulLeftRight R (e, f)).baseChange S =
      mulLeftRight S ((1 : S) ⊗ₜ[R] e, (1 : S) ⊗ₜ[R] f) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s a
  simp only [baseChange_tmul, mulLeftRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

end LinearMap
