/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# Fibonacci powers of `A * B` on the torus

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and let `P = A * B`. Under `torusEquiv`, `P` acts on `ℤ²` by the hyperbolic matrix
`!![2, 1; 1, 1]`, the square of the Fibonacci matrix. Its powers therefore have Fibonacci
entries: with `F₀ = 0`, `F₁ = 1`,

* `P ^ n` sends `a` to `a ^ F_{2n+1} * b ^ F_{2n}` for every `n : ℕ`;
* `P ^ (m + 1)` sends `b` to `a ^ F_{2m+2} * b ^ F_{2m+1}` for every `m : ℕ`.

In particular the positive powers grow and `P` has infinite order.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusFibProduct`: the automorphism `P = A * B`.
* `torusFibProduct_apply_a/b`: `P a = a ^ 2 * b`, `P b = a * b`.
* `torusFibProduct_pow_apply_a`: `P ^ n a = a ^ F_{2n+1} * b ^ F_{2n}`.
* `torusFibProduct_pow_apply_b`: `P ^ (m + 1) b = a ^ F_{2m+2} * b ^ F_{2m+1}`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The product `P = A * B` of the two standard torus Dehn twists. -/
def torusFibProduct : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * twistB (m := 0) (0 : Fin 1) 1

/-- The product sends the first torus generator `a` to `a ^ 2 * b`. -/
theorem torusFibProduct_apply_a :
    torusFibProduct (a 1 0 0) = a 1 0 0 ^ (2 : ℤ) * b 1 0 0 := by
  calc
    torusFibProduct (a 1 0 0)
        = twistA (m := 0) (0 : Fin 1) 1
            (twistB (m := 0) (0 : Fin 1) 1 (a 1 0 0)) := by
          rw [torusFibProduct, MulAut.mul_apply]
    _ = twistA (m := 0) (0 : Fin 1) 1 (b 1 0 0 * a 1 0 0) := by
          rw [twistB_a_self, zpow_one]
    _ = twistA (m := 0) (0 : Fin 1) 1 (b 1 0 0) *
          twistA (m := 0) (0 : Fin 1) 1 (a 1 0 0) := by
          rw [map_mul]
    _ = (a 1 0 0 * b 1 0 0) * a 1 0 0 := by
          rw [twistA_b_self, zpow_one, twistA_a]
    _ = a 1 0 0 * (b 1 0 0 * a 1 0 0) := by
          rw [mul_assoc]
    _ = a 1 0 0 * (a 1 0 0 * b 1 0 0) := by
          rw [(commute_torus_a_b.symm).eq]
    _ = (a 1 0 0 * a 1 0 0) * b 1 0 0 := by
          rw [← mul_assoc]
    _ = a 1 0 0 ^ (2 : ℤ) * b 1 0 0 := by
          rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]

/-- The product sends the second torus generator `b` to `a * b`. -/
theorem torusFibProduct_apply_b :
    torusFibProduct (b 1 0 0) = a 1 0 0 * b 1 0 0 := by
  simp [torusFibProduct, MulAut.mul_apply, twistA_b_self, twistB_b]

/-- On a positive monomial `a ^ u * b ^ v`, the product sends the exponent pair `(u, v)` to
`(2 * u + v, u + v)`. -/
private theorem torusFibProduct_apply_zpow_mul (u v : ℤ) :
    torusFibProduct (a 1 0 0 ^ u * b 1 0 0 ^ v) =
      a 1 0 0 ^ (2 * u + v) * b 1 0 0 ^ (u + v) := by
  rw [map_mul, map_zpow, map_zpow, torusFibProduct_apply_a, torusFibProduct_apply_b]
  have hcomm : Commute (a 1 0 0) (b 1 0 0) := commute_torus_a_b
  have hcomm2 : Commute (b 1 0 0 ^ u) (a 1 0 0 ^ v) := hcomm.symm.zpow_zpow u v
  have h1 : (a 1 0 0 ^ (2 : ℤ) * b 1 0 0) ^ u =
      (a 1 0 0 ^ (2 : ℤ)) ^ u * b 1 0 0 ^ u :=
    (hcomm.zpow_left (2 : ℤ)).mul_zpow u
  have h2 : (a 1 0 0 * b 1 0 0) ^ v = a 1 0 0 ^ v * b 1 0 0 ^ v :=
    hcomm.mul_zpow v
  have h3 : (a 1 0 0 ^ (2 : ℤ)) ^ u = a 1 0 0 ^ (2 * u) := by
    rw [← zpow_mul]
  calc
    (a 1 0 0 ^ (2 : ℤ) * b 1 0 0) ^ u * (a 1 0 0 * b 1 0 0) ^ v
        = ((a 1 0 0 ^ (2 : ℤ)) ^ u * b 1 0 0 ^ u) *
            (a 1 0 0 ^ v * b 1 0 0 ^ v) := by
          rw [h1, h2]
    _ = (a 1 0 0 ^ (2 * u) * b 1 0 0 ^ u) *
            (a 1 0 0 ^ v * b 1 0 0 ^ v) := by
          rw [h3]
    _ = a 1 0 0 ^ (2 * u) *
            ((b 1 0 0 ^ u * a 1 0 0 ^ v) * b 1 0 0 ^ v) := by
          rw [mul_assoc, ← mul_assoc (b 1 0 0 ^ u) (a 1 0 0 ^ v)]
    _ = a 1 0 0 ^ (2 * u) *
            ((a 1 0 0 ^ v * b 1 0 0 ^ u) * b 1 0 0 ^ v) := by
          rw [hcomm2.eq]
    _ = a 1 0 0 ^ (2 * u) * (a 1 0 0 ^ v * (b 1 0 0 ^ u * b 1 0 0 ^ v)) := by
          rw [mul_assoc]
    _ = a 1 0 0 ^ (2 * u) * a 1 0 0 ^ v * b 1 0 0 ^ (u + v) := by
          rw [mul_assoc, ← zpow_add]
    _ = a 1 0 0 ^ (2 * u + v) * b 1 0 0 ^ (u + v) := by
          rw [← zpow_add]

/-- The positive powers of `P` act on `a` by the odd-indexed Fibonacci exponents. -/
theorem torusFibProduct_pow_apply_a (n : ℕ) :
    (torusFibProduct ^ n) (a 1 0 0) =
      a 1 0 0 ^ (Nat.fib (2 * n + 1) : ℤ) * b 1 0 0 ^ (Nat.fib (2 * n) : ℤ) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, torusFibProduct_apply_zpow_mul]
      have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
      have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [h1, h2, Nat.fib_add_two, Nat.fib_add_two]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring

/-- The positive powers of `P` act on `b` by the even-indexed Fibonacci exponents. -/
theorem torusFibProduct_pow_apply_b (m : ℕ) :
    (torusFibProduct ^ (m + 1)) (b 1 0 0) =
      a 1 0 0 ^ (Nat.fib (2 * m + 2) : ℤ) * b 1 0 0 ^ (Nat.fib (2 * m + 1) : ℤ) := by
  induction m with
  | zero =>
      simpa [Nat.fib] using torusFibProduct_apply_b
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by ring, pow_succ', MulAut.mul_apply, ih,
        torusFibProduct_apply_zpow_mul]
      have hF1 : Nat.fib (2 * (m + 1) + 2) =
          2 * Nat.fib (2 * m + 2) + Nat.fib (2 * m + 1) := by
        have hF0 : Nat.fib ((2 * m + 2) + 2) =
            Nat.fib (2 * m + 2) + Nat.fib (2 * m + 2 + 1) := Nat.fib_add_two
        have hF : Nat.fib ((2 * m + 1) + 2) =
            Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, hF0,
          show 2 * m + 2 + 1 = (2 * m + 1) + 2 by ring, hF]
        ring
      have hF2 : Nat.fib (2 * (m + 1) + 1) =
          Nat.fib (2 * m + 2) + Nat.fib (2 * m + 1) := by
        have hF : Nat.fib ((2 * m + 1) + 2) =
            Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, hF]
        ring
      rw [hF1, hF2]
      congr 1

end Orientable

end SurfaceGroup

end TauCeti
