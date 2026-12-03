/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Square-preserving maps of Jordan algebras

`AddMonoidHom.map_mul_of_map_mul_self` recovers the product from squares by
polarization, using `IsSMulRegular` to cancel doubling in the codomain.
-/

public section

namespace AddMonoidHom

/-- An additive map preserving squares between commutative nonassociative semirings
preserves multiplication if addition is cancellative and doubling is injective in the codomain. -/
theorem map_mul_of_map_mul_self {A B : Type*} [NonUnitalNonAssocCommSemiring A]
    [NonUnitalNonAssocCommSemiring B] [IsCancelAdd B]
    (f : A →+ B) (h2 : IsSMulRegular B (2 : ℕ))
    (hf : ∀ x, f (x * x) = f x * f x) (x y : A) : f (x * y) = f x * f y := by
  have h := hf (x + y)
  simp only [add_mul, mul_add, map_add, hf x, hf y, mul_comm y x, mul_comm (f y) (f x)] at h
  have doubled : f (x * y) + f (x * y) = f x * f y + f x * f y := by
    apply add_left_cancel (a := f x * f x + f y * f y)
    calc
      _ = f x * f x + f (x * y) + (f (x * y) + f y * f y) := by ac_rfl
      _ = f x * f x + f x * f y + (f x * f y + f y * f y) := h
      _ = _ := by ac_rfl
  exact h2 (by simpa only [two_nsmul] using doubled)

end AddMonoidHom
