/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Defs

/-!
# Recovering Jordan products from squares

`TauCeti.LinearMap.map_mul_of_map_sq` recovers the product from squares by
polarization and cancellation of doubling. It uses neither the Jordan identity nor
formal reality.
-/

public section

namespace TauCeti.LinearMap

/-- A linear map between commutative nonassociative semirings that preserves squares
also preserves products if addition is cancellative and doubling is injective in the
codomain. -/
theorem map_mul_of_map_sq {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocCommSemiring A] [NonUnitalNonAssocCommSemiring B]
    [IsLeftCancelAdd B] [Module R A] [Module R B] (f : A →ₗ[R] B)
    (hf : ∀ x, f (x * x) = f x * f x) (h2 : IsSMulRegular B (2 : ℕ)) (x y : A) :
    f (x * y) = f x * f y := by
  have hsum : f ((x + y) * (x + y)) = (f x + f y) * (f x + f y) := by
    simpa only [map_add] using hf (x + y)
  simp only [add_mul, mul_add, mul_comm y x, mul_comm (f y) (f x), map_add, hf,
    add_assoc] at hsum
  have hcross : f y * f y + (f (x * y) + f (x * y)) =
      f y * f y + (f x * f y + f x * f y) := by
    simpa only [add_comm (f y * f y), add_assoc] using add_left_cancel hsum
  apply h2
  simpa only [two_nsmul] using add_left_cancel hcross

end TauCeti.LinearMap
