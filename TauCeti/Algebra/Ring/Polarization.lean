/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Defs

/-!
# Polarization of square-preserving additive maps

`TauCeti.map_mul_add_mul_of_map_mul_self` recovers the anticommutator from three
square identities by additive cancellation. For commutative multiplication,
`TauCeti.map_mul_of_map_mul_self` then recovers the product by cancelling doubling.
-/

public section

namespace TauCeti

/-- An additive map preserves the anticommutator of `x` and `y` if it preserves
the squares of `x`, `y` and `x + y` and the codomain has left-cancellative addition. -/
theorem map_mul_add_mul_of_map_mul_self {F A B : Type*}
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [IsLeftCancelAdd B]
    [FunLike F A B] [AddHomClass F A B] (f : F) {x y : A}
    (hx : f (x * x) = f x * f x) (hy : f (y * y) = f y * f y)
    (hxy : f ((x + y) * (x + y)) = f (x + y) * f (x + y)) :
    f (x * y + y * x) = f x * f y + f y * f x := by
  simp only [add_mul, mul_add, map_add, hx, hy] at hxy
  rw [map_add]
  apply add_left_cancel (a := f x * f x + f y * f y)
  convert hxy using 1 <;> ac_rfl

/-- An additive map between commutative nonassociative semirings that preserves
squares preserves products if addition is left-cancellative and doubling is
injective in the codomain. -/
theorem map_mul_of_map_mul_self {F A B : Type*}
    [NonUnitalNonAssocCommSemiring A] [NonUnitalNonAssocCommSemiring B] [IsLeftCancelAdd B]
    [FunLike F A B] [AddHomClass F A B] (f : F)
    (hf : ∀ x, f (x * x) = f x * f x) (h2 : IsSMulRegular B (2 : ℕ)) (x y : A) :
    f (x * y) = f x * f y := by
  apply h2
  simpa only [two_nsmul, mul_comm y x, mul_comm (f y) (f x), map_add] using
    map_mul_add_mul_of_map_mul_self f (hf x) (hf y) (hf (x + y))

end TauCeti
