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
solution `c` of `c * b = a`, to the quotient `f a / f b` as soon as `f b ≠ 0`. The case of the
quotients `(1 - qʳ) / (1 - tʳ)` specializes the weights of Macdonald's `(q, t)`-scalar product.

## Main results

* `RingHom.map_eq_div_of_mul_eq`: if `c * b = a` and `f b ≠ 0`, then `f c = f a / f b`.
* `RingHom.map_eq_one_sub_pow_div_one_sub_pow`: if `c * (1 - t ^ r) = 1 - q ^ r` and
  `f t ^ r ≠ 1`, then `f c = (1 - f q ^ r) / (1 - f t ^ r)`.
-/

public section

/-- A homomorphism `f : A →+* F` to a division semiring maps a solution `c` of `c * b = a` to the
quotient `f a / f b`, when `f b ≠ 0`. -/
theorem RingHom.map_eq_div_of_mul_eq {A F : Type*} [Semiring A] [DivisionSemiring F]
    (f : A →+* F) {a b c : A} (hc : c * b = a) (hb : f b ≠ 0) : f c = f a / f b :=
  eq_div_of_mul_eq hb (by rw [← map_mul, hc])

/-- A homomorphism `f : A →+* F` to a division ring maps an element `c` with
`c * (1 - tʳ) = 1 - qʳ` to the quotient `(1 - (f q)ʳ) / (1 - (f t)ʳ)`, when `(f t)ʳ ≠ 1`. -/
theorem RingHom.map_eq_one_sub_pow_div_one_sub_pow {A F : Type*} [Ring A] [DivisionRing F]
    (f : A →+* F) {q t c : A} {r : ℕ} (hc : c * (1 - t ^ r) = 1 - q ^ r) (ht : f t ^ r ≠ 1) :
    f c = (1 - f q ^ r) / (1 - f t ^ r) := by
  simpa using f.map_eq_div_of_mul_eq hc (by simpa [sub_ne_zero] using ht.symm)
