/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# The hyperbolic element `A * B` of the torus mapping class group

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and put `P = A * B`. Under `torusEquiv`, `P` acts on `ℤ²` by the hyperbolic matrix
`!![2, 1; 1, 1]`: on generators, `P a = a ^ 2 * b` and `P b = a * b`. The positive cone
`{a ^ u * b ^ v | u, v ≥ 1}` is preserved by `P`, with exponents transformed by
`(u, v) ↦ (2u + v, u + v)`; in particular every positive power `P ^ n` (`n ≥ 1`) sends `a` to
`a ^ u * b ^ v` with `v ≥ 1`, so `P ^ n ≠ 1`. Hence `P` has infinite order.

This contrasts with the finite-order elements `A * B⁻¹` (order six), `A * B⁻¹ * A` (order four),
and the braid relation between `A` and `B⁻¹`; together they describe the standard generating
elements of `SL₂(ℤ) ≅ Mod⁺(T²)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusHyperbolic`: the automorphism `A * B`.
* `torusHyperbolic_apply_a/b`: `P a = a ^ 2 * b`, `P b = a * b`.
* `torusHyperbolic_not_isOfFinOrder`: `P` has infinite order.
* `orderOf_torusHyperbolic`: `orderOf P = 0`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The hyperbolic product `P = A * B` of the two standard torus Dehn twists. -/
def torusHyperbolic : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * twistB (m := 0) (0 : Fin 1) 1

/-- The hyperbolic product sends the first torus generator `a` to `a ^ 2 * b`. -/
theorem torusHyperbolic_apply_a :
    torusHyperbolic (a 1 0 0) = a 1 0 0 ^ (2 : ℤ) * b 1 0 0 := by
  calc
    torusHyperbolic (a 1 0 0)
        = twistA (m := 0) (0 : Fin 1) 1
            (twistB (m := 0) (0 : Fin 1) 1 (a 1 0 0)) := by
          rw [torusHyperbolic, MulAut.mul_apply]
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

/-- The hyperbolic product sends the second torus generator `b` to `a * b`. -/
theorem torusHyperbolic_apply_b :
    torusHyperbolic (b 1 0 0) = a 1 0 0 * b 1 0 0 := by
  simp [torusHyperbolic, MulAut.mul_apply, twistA_b_self, twistB_b]

/-- On a positive monomial `a ^ u * b ^ v`, the hyperbolic product sends the exponent pair
`(u, v)` to `(2 * u + v, u + v)`. -/
private theorem torusHyperbolic_apply_zpow_mul (u v : ℤ) :
    torusHyperbolic (a 1 0 0 ^ u * b 1 0 0 ^ v) =
      a 1 0 0 ^ (2 * u + v) * b 1 0 0 ^ (u + v) := by
  rw [map_mul, map_zpow, map_zpow, torusHyperbolic_apply_a, torusHyperbolic_apply_b]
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

/-- Every positive power of `P` sends `a` to a positive monomial `a ^ u * b ^ v` with
`u, v ≥ 1`. -/
private theorem torusHyperbolic_pow_apply_a (n : ℕ) (hn : 1 ≤ n) :
    ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧
      (torusHyperbolic ^ n) (a 1 0 0) = a 1 0 0 ^ u * b 1 0 0 ^ v := by
  induction n, hn using Nat.le_induction with
  | base =>
      exact ⟨2, 1, by norm_num, by norm_num, by simpa [zpow_one] using torusHyperbolic_apply_a⟩
  | succ n _ ih =>
      obtain ⟨u, v, hu, hv, h⟩ := ih
      refine ⟨2 * u + v, u + v, by linarith, by linarith, ?_⟩
      rw [pow_succ', MulAut.mul_apply, h, torusHyperbolic_apply_zpow_mul]

/-- No positive power of `P` fixes `a`. -/
private theorem torusHyperbolic_pow_apply_a_ne (n : ℕ) (hn : 1 ≤ n) :
    (torusHyperbolic ^ n) (a 1 0 0) ≠ a 1 0 0 := by
  intro hpow
  obtain ⟨u, v, -, hv, h⟩ := torusHyperbolic_pow_apply_a n hn
  have hcoord := congrArg
    (fun x : Multiplicative (Fin 2 → ℤ) => (Multiplicative.toAdd x) 1)
    (congrArg torusEquiv hpow)
  rw [h, map_mul, map_zpow, map_zpow, torusEquiv_a, torusEquiv_b] at hcoord
  simp [Pi.single] at hcoord
  linarith

/-- The hyperbolic product `A * B` has infinite order. -/
theorem torusHyperbolic_not_isOfFinOrder : ¬ IsOfFinOrder torusHyperbolic := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
  apply torusHyperbolic_pow_apply_a_ne n hn1
  have h := congrArg (fun φ : MulAut (Orientable 1 0) => φ (a 1 0 0)) hpow
  simpa using h

/-- **The order of `A * B` is zero (infinite).** -/
theorem orderOf_torusHyperbolic : orderOf torusHyperbolic = 0 :=
  orderOf_eq_zero_iff.mpr torusHyperbolic_not_isOfFinOrder

end Orientable

end SurfaceGroup

end TauCeti
