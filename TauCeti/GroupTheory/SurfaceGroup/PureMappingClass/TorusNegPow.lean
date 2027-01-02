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
# Negative Fibonacci powers of `A * B` on the torus

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and put `P = A * B`. Under `torusEquiv`, `P` acts by the hyperbolic matrix
`!![2, 1; 1, 1]`, whose inverse is `!![1, -1; -1, 2]`. Its negative powers therefore also have
Fibonacci entries: with `F₀ = 0`, `F₁ = 1`,

* `(P⁻¹) ^ (m + 1)` sends `a` to `a ^ F_{2m+1} * b ^ (-F_{2m+2})`;
* `(P⁻¹) ^ (m + 1)` sends `b` to `a ^ (-F_{2m+2}) * b ^ F_{2m+3}`.

For example `P⁻² a = a² b⁻³` and `P⁻² b = a⁻³ b⁵`. Together with the positive-power formulas
for `P`, this gives all integer powers of the hyperbolic product `A * B`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusTwistABInv`: the inverse `P⁻¹ = (A * B)⁻¹`.
* `torusTwistABInv_apply_a/b`: `P⁻¹ a = a * b⁻¹`, `P⁻¹ b = a⁻¹ * b²`.
* `torusTwistABInv_pow_apply_a`: `(P⁻¹) ^ (m + 1) a = a ^ F_{2m+1} * b ^ (-F_{2m+2})`.
* `torusTwistABInv_pow_apply_b`: `(P⁻¹) ^ (m + 1) b = a ^ (-F_{2m+2}) * b ^ F_{2m+3}`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The inverse `P⁻¹ = (A * B)⁻¹` of the hyperbolic twist product `P = A * B`. -/
def torusTwistABInv : MulAut (Orientable 1 0) :=
  (twistA (m := 0) (0 : Fin 1) 1 * twistB (m := 0) (0 : Fin 1) 1)⁻¹

/-- `P⁻¹` sends `a` to `a * b⁻¹`. -/
theorem torusTwistABInv_apply_a :
    torusTwistABInv (a 1 0 0) = a 1 0 0 * (b 1 0 0)⁻¹ := by
  calc
    torusTwistABInv (a 1 0 0)
        = (twistB (m := 0) (0 : Fin 1) 1)⁻¹
            ((twistA (m := 0) (0 : Fin 1) 1)⁻¹ (a 1 0 0)) := by
          rw [torusTwistABInv, mul_inv_rev, MulAut.mul_apply]
    _ = (twistB (m := 0) (0 : Fin 1) 1)⁻¹ (a 1 0 0) := by
          rw [twistA_inv, twistA_a]
    _ = twistB (m := 0) (0 : Fin 1) (-1) (a 1 0 0) := by
          rw [twistB_inv]
    _ = b 1 0 0 ^ (-1 : ℤ) * a 1 0 0 := by
          rw [twistB_a_self]
    _ = (b 1 0 0)⁻¹ * a 1 0 0 := by rw [zpow_neg, zpow_one]
    _ = a 1 0 0 * (b 1 0 0)⁻¹ := (commute_torus_a_b.symm.inv_left).eq

/-- `P⁻¹` sends `b` to `a⁻¹ * b²`. -/
theorem torusTwistABInv_apply_b :
    torusTwistABInv (b 1 0 0) = (a 1 0 0)⁻¹ * b 1 0 0 ^ (2 : ℤ) := by
  calc
    torusTwistABInv (b 1 0 0)
        = (twistB (m := 0) (0 : Fin 1) 1)⁻¹
            ((twistA (m := 0) (0 : Fin 1) 1)⁻¹ (b 1 0 0)) := by
          rw [torusTwistABInv, mul_inv_rev, MulAut.mul_apply]
    _ = (twistB (m := 0) (0 : Fin 1) 1)⁻¹
          ((a 1 0 0)⁻¹ * b 1 0 0) := by
          rw [twistA_inv, twistA_b_self, zpow_neg, zpow_one]
    _ = (twistB (m := 0) (0 : Fin 1) 1)⁻¹ ((a 1 0 0)⁻¹) *
          (twistB (m := 0) (0 : Fin 1) 1)⁻¹ (b 1 0 0) := by
          rw [map_mul]
    _ = ((twistB (m := 0) (0 : Fin 1) 1)⁻¹ (a 1 0 0))⁻¹ * b 1 0 0 := by
          rw [show (twistB (m := 0) (0 : Fin 1) 1)⁻¹ ((a 1 0 0)⁻¹) =
            ((twistB (m := 0) (0 : Fin 1) 1)⁻¹ (a 1 0 0))⁻¹ from map_inv _ _,
            twistB_inv, twistB_b]
    _ = ((b 1 0 0)⁻¹ * a 1 0 0)⁻¹ * b 1 0 0 := by
          rw [twistB_inv, twistB_a_self, zpow_neg, zpow_one]
    _ = (a 1 0 0)⁻¹ * b 1 0 0 * b 1 0 0 := by
          rw [mul_inv_rev, inv_inv]
    _ = (a 1 0 0)⁻¹ * b 1 0 0 ^ (2 : ℤ) := by
          rw [mul_assoc, show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]

/-- On a monomial `a ^ u * b ^ v`, `P⁻¹` sends the exponent pair `(u, v)` to
`(u - v, -u + 2v)`. -/
private theorem torusTwistABInv_apply_zpow_mul (u v : ℤ) :
    torusTwistABInv (a 1 0 0 ^ u * b 1 0 0 ^ v) =
      a 1 0 0 ^ (u - v) * b 1 0 0 ^ (-u + 2 * v) := by
  rw [map_mul, map_zpow, map_zpow, torusTwistABInv_apply_a, torusTwistABInv_apply_b]
  have hcomm : Commute (a 1 0 0) (b 1 0 0) := commute_torus_a_b
  have h1 : (a 1 0 0 * (b 1 0 0)⁻¹) ^ u =
      a 1 0 0 ^ u * (b 1 0 0)⁻¹ ^ u :=
    hcomm.inv_right.mul_zpow u
  have h2 : ((a 1 0 0)⁻¹ * b 1 0 0 ^ (2 : ℤ)) ^ v =
      ((a 1 0 0)⁻¹) ^ v * (b 1 0 0 ^ (2 : ℤ)) ^ v :=
    (hcomm.inv_left.zpow_right 2).mul_zpow v
  have h3 : (b 1 0 0)⁻¹ ^ u = b 1 0 0 ^ (-u) := by rw [inv_zpow']
  have h4 : ((a 1 0 0)⁻¹) ^ v = a 1 0 0 ^ (-v) := by rw [inv_zpow']
  have h5 : (b 1 0 0 ^ (2 : ℤ)) ^ v = b 1 0 0 ^ (2 * v) := by rw [← zpow_mul]
  have hcomm2 : Commute (b 1 0 0 ^ (-u)) (a 1 0 0 ^ (-v)) :=
    hcomm.symm.zpow_zpow (-u) (-v)
  calc
    (a 1 0 0 * (b 1 0 0)⁻¹) ^ u * ((a 1 0 0)⁻¹ * b 1 0 0 ^ (2 : ℤ)) ^ v
        = (a 1 0 0 ^ u * b 1 0 0 ^ (-u)) *
            (a 1 0 0 ^ (-v) * b 1 0 0 ^ (2 * v)) := by
          rw [h1, h2, h3, h4, h5]
    _ = a 1 0 0 ^ u *
            (a 1 0 0 ^ (-v) * (b 1 0 0 ^ (-u) * b 1 0 0 ^ (2 * v))) := by
          rw [mul_assoc, ← mul_assoc (b 1 0 0 ^ (-u)),
            hcomm2.eq, mul_assoc]
    _ = (a 1 0 0 ^ u * a 1 0 0 ^ (-v)) *
            (b 1 0 0 ^ (-u) * b 1 0 0 ^ (2 * v)) := by
          rw [← mul_assoc]
    _ = a 1 0 0 ^ (u - v) * b 1 0 0 ^ (-u + 2 * v) := by
          rw [← zpow_add, ← zpow_add]
          congr 1

/-- The `(m + 1)`-st negative power of `P` acts on `a` by the odd/even Fibonacci exponents. -/
theorem torusTwistABInv_pow_apply_a (m : ℕ) :
    (torusTwistABInv ^ (m + 1)) (a 1 0 0) =
      a 1 0 0 ^ (Nat.fib (2 * m + 1) : ℤ) *
        b 1 0 0 ^ (-(Nat.fib (2 * m + 2) : ℤ)) := by
  induction m with
  | zero => simpa [Nat.fib] using torusTwistABInv_apply_a
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by ring, pow_succ', MulAut.mul_apply, ih,
        torusTwistABInv_apply_zpow_mul]
      have hF1 : Nat.fib (2 * (m + 1) + 1) =
          Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.fib_add_two]
      have hF2 : Nat.fib (2 * (m + 1) + 2) =
          2 * Nat.fib (2 * m + 2) + Nat.fib (2 * m + 1) := by
        have hF0 : Nat.fib ((2 * m + 2) + 2) =
            Nat.fib (2 * m + 2) + Nat.fib (2 * m + 2 + 1) := Nat.fib_add_two
        have hF : Nat.fib ((2 * m + 1) + 2) =
            Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, hF0,
          show 2 * m + 2 + 1 = (2 * m + 1) + 2 by ring, hF]
        ring
      rw [hF1, hF2]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring

/-- The `(m + 1)`-st negative power of `P` acts on `b` by the even/odd Fibonacci exponents. -/
theorem torusTwistABInv_pow_apply_b (m : ℕ) :
    (torusTwistABInv ^ (m + 1)) (b 1 0 0) =
      a 1 0 0 ^ (-(Nat.fib (2 * m + 2) : ℤ)) *
        b 1 0 0 ^ (Nat.fib (2 * m + 3) : ℤ) := by
  induction m with
  | zero => simpa [Nat.fib] using torusTwistABInv_apply_b
  | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by ring, pow_succ', MulAut.mul_apply, ih,
        torusTwistABInv_apply_zpow_mul]
      have hF1 : Nat.fib (2 * (m + 1) + 2) =
          Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, Nat.fib_add_two]
      have hF2 : Nat.fib (2 * (m + 1) + 3) =
          2 * Nat.fib (2 * m + 3) + Nat.fib (2 * m + 2) := by
        have hF0 : Nat.fib ((2 * m + 3) + 2) =
            Nat.fib (2 * m + 3) + Nat.fib (2 * m + 3 + 1) := Nat.fib_add_two
        have hF : Nat.fib ((2 * m + 2) + 2) =
            Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
        rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by ring, hF0,
          show 2 * m + 3 + 1 = (2 * m + 2) + 2 by ring, hF]
        ring
      rw [hF1, hF2]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring

end Orientable

end SurfaceGroup

end TauCeti
