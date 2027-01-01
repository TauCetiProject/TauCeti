/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# The six-power cycle of `M = A * B⁻¹` on the torus

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and put `M = A * B⁻¹`. Under `torusEquiv`, `M` acts by `!![0, 1; -1, 1]`. Its powers
run through a complete six-periodic cycle on the two generators:

| power | image of `a` | image of `b` |
|-------|--------------|--------------|
| `M`   | `b⁻¹`        | `a * b`      |
| `M²`  | `b⁻¹ * a⁻¹`  | `a`          |
| `M³`  | `a⁻¹`        | `b⁻¹`        |
| `M⁴`  | `b`          | `a⁻¹ * b⁻¹`  |
| `M⁵`  | `a * b`      | `a⁻¹`        |
| `M⁶`  | `1`          | `1`          |

In particular `M⁶ = 1` and `M` has order six (the order statement itself is proved separately); the
table records the full cycle of powers on the torus generators.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusSixthOrder`: the automorphism `M = A * B⁻¹`.
* `torusSixthOrder_apply_a/b`: the action of `M`.
* `torusSixthOrder_sq_apply_a/b`: the action of `M²`.
* `torusSixthOrder_pow_three_apply_a/b`: the action of `M³` (inversion).
* `torusSixthOrder_pow_four_apply_a/b`: the action of `M⁴`.
* `torusSixthOrder_pow_five_apply_a/b`: the action of `M⁵`.
* `torusSixthOrder_pow_six`: `M⁶ = 1`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The order-six product `M = A * B⁻¹` of the two standard torus Dehn twists. -/
def torusSixthOrder : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹

/-- Two automorphisms of `S⁺(1, 0)` agreeing on the two handle generators are equal. -/
private theorem mulAut_ext_generators_cycle {f g : MulAut (Orientable 1 0)}
    (ha : f (a 1 0 0) = g (a 1 0 0)) (hb : f (b 1 0 0) = g (b 1 0 0)) : f = g := by
  have h : f.toMonoidHom = g.toMonoidHom := by
    apply Orientable.hom_ext
    · intro i
      fin_cases i
      exact ha
    · intro i
      fin_cases i
      exact hb
    · intro i
      exact i.elim0
  apply MulEquiv.ext
  intro x
  exact congrArg (fun φ : Orientable 1 0 →* Orientable 1 0 => φ x) h

/-- `M` sends the first torus generator `a` to `b⁻¹`. -/
theorem torusSixthOrder_apply_a :
    torusSixthOrder (a 1 0 0) = (b 1 0 0)⁻¹ := by
  simp [torusSixthOrder, MulAut.mul_apply, twistA_a, twistA_b_self, twistB_a_self,
    twistB_inv]

/-- `M` sends the second torus generator `b` to `a * b`. -/
theorem torusSixthOrder_apply_b :
    torusSixthOrder (b 1 0 0) = a 1 0 0 * b 1 0 0 := by
  simp [torusSixthOrder, MulAut.mul_apply, twistA_b_self, twistB_b]

/-- `M²` sends `a` to `b⁻¹ * a⁻¹`. -/
theorem torusSixthOrder_sq_apply_a :
    (torusSixthOrder ^ 2) (a 1 0 0) = (b 1 0 0)⁻¹ * (a 1 0 0)⁻¹ := by
  rw [pow_two, MulAut.mul_apply, torusSixthOrder_apply_a, map_inv, torusSixthOrder_apply_b,
    mul_inv_rev]

/-- `M²` sends `b` to `a`. -/
theorem torusSixthOrder_sq_apply_b :
    (torusSixthOrder ^ 2) (b 1 0 0) = a 1 0 0 := by
  rw [pow_two, MulAut.mul_apply, torusSixthOrder_apply_b, map_mul, torusSixthOrder_apply_a,
    torusSixthOrder_apply_b]
  rw [← mul_assoc, (commute_torus_a_b.symm.inv_left).eq, mul_assoc, inv_mul_cancel, mul_one]

/-- `M³` inverts the first torus generator. -/
theorem torusSixthOrder_pow_three_apply_a :
    (torusSixthOrder ^ 3) (a 1 0 0) = (a 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_a, map_inv, torusSixthOrder_sq_apply_b]

/-- `M³` inverts the second torus generator. -/
theorem torusSixthOrder_pow_three_apply_b :
    (torusSixthOrder ^ 3) (b 1 0 0) = (b 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_b, map_mul, torusSixthOrder_sq_apply_a,
    torusSixthOrder_sq_apply_b]
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- `M⁴` sends `a` to `b`. -/
theorem torusSixthOrder_pow_four_apply_a :
    (torusSixthOrder ^ 4) (a 1 0 0) = b 1 0 0 := by
  rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_a, map_inv, torusSixthOrder_pow_three_apply_b, inv_inv]

/-- `M⁴` sends `b` to `a⁻¹ * b⁻¹`. -/
theorem torusSixthOrder_pow_four_apply_b :
    (torusSixthOrder ^ 4) (b 1 0 0) = (a 1 0 0)⁻¹ * (b 1 0 0)⁻¹ := by
  rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_b, map_mul, torusSixthOrder_pow_three_apply_a,
    torusSixthOrder_pow_three_apply_b]

/-- `M⁵` sends `a` to `a * b`. -/
theorem torusSixthOrder_pow_five_apply_a :
    (torusSixthOrder ^ 5) (a 1 0 0) = a 1 0 0 * b 1 0 0 := by
  rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_a, map_inv, torusSixthOrder_pow_four_apply_b]
  rw [mul_inv_rev, inv_inv, inv_inv]
  exact (commute_torus_a_b.symm).eq

/-- `M⁵` sends `b` to `a⁻¹`. -/
theorem torusSixthOrder_pow_five_apply_b :
    (torusSixthOrder ^ 5) (b 1 0 0) = (a 1 0 0)⁻¹ := by
  rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusSixthOrder_apply_b, map_mul, torusSixthOrder_pow_four_apply_a,
    torusSixthOrder_pow_four_apply_b]
  rw [← mul_assoc, (commute_torus_a_b.symm.inv_right).eq, mul_assoc, mul_inv_cancel, mul_one]

/-- `M⁶ = 1`. -/
theorem torusSixthOrder_pow_six : torusSixthOrder ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
  apply mulAut_ext_generators_cycle
  · rw [pow_two, MulAut.mul_apply, torusSixthOrder_pow_three_apply_a, map_inv,
      torusSixthOrder_pow_three_apply_a, inv_inv]
    rfl
  · rw [pow_two, MulAut.mul_apply, torusSixthOrder_pow_three_apply_b, map_inv,
      torusSixthOrder_pow_three_apply_b, inv_inv]
    rfl

end Orientable

end SurfaceGroup

end TauCeti
