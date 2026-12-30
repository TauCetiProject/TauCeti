/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Ring homomorphisms to division rings

A ring homomorphism `f : A →+* F` to a division ring sends an exact quotient in `A`, that is, a
solution `c` of `c * b = a`, to the quotient `f a / f b` as soon as `f b ≠ 0`. We record the case of
the quotients `(1 - qʳ) / (1 - tʳ)`, which specializes the weights of Macdonald's `(q, t)`-scalar
product.

## Main results

* `RingHom.map_eq_one_sub_pow_div_one_sub_pow`: if `c * (1 - t ^ r) = 1 - q ^ r` and
  `f t ^ r ≠ 1`, then `f c = (1 - f q ^ r) / (1 - f t ^ r)`.
-/

public section

/-- A homomorphism `f : A →+* F` to a division ring maps an element `c` with
`c * (1 - tʳ) = 1 - qʳ` to the quotient `(1 - (f q)ʳ) / (1 - (f t)ʳ)`, when `(f t)ʳ ≠ 1`. -/
theorem RingHom.map_eq_one_sub_pow_div_one_sub_pow {A F : Type*} [Ring A] [DivisionRing F]
    (f : A →+* F) {q t c : A} {r : ℕ} (hc : c * (1 - t ^ r) = 1 - q ^ r) (ht : f t ^ r ≠ 1) :
    f c = (1 - f q ^ r) / (1 - f t ^ r) :=
  eq_div_of_mul_eq (sub_ne_zero.2 ht.symm) (by simpa using congrArg f hc)
