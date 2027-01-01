/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# The order-four relation for `A * B⁻¹ * A`

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and put `S = A * B⁻¹ * A`. Under `torusEquiv`, `S` acts on `ℤ²` by the matrix
`!![0, 1; -1, 0]` (the rotation by a quarter turn); its square acts by `-I` on both generators,
so `S ^ 4 = 1`, `S ^ 2 ≠ 1`, and `orderOf S = 4`. Moreover `S ^ 2` equals `(A * B⁻¹) ^ 3`,
both being the central involution `-I`. This is the order-four relation for the standard
generators of `SL₂(ℤ) ≅ Mod⁺(T²)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusTwistS`: `A * B⁻¹ * A`.
* `torusTwistS_apply_a/b`: `S a = b⁻¹`, `S b = a`.
* `torusTwistS_sq_apply_a/b`: `S ^ 2` inverts both generators.
* `torusTwistS_sq_eq_braid_cube`: `S ^ 2 = (A * B⁻¹) ^ 3`.
* `torusTwistS_sq_sq`, `torusTwistS_pow_four`, `torusTwistS_sq_ne_one`.
* `orderOf_torusTwistS`: `orderOf S = 4`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The quarter-turn product `S = A * B⁻¹ * A` of the two standard torus Dehn twists. -/
def torusTwistS : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹ *
    twistA (m := 0) (0 : Fin 1) 1

/-- Two automorphisms of `S⁺(1, 0)` agreeing on the two handle generators are equal. -/
private theorem mulAut_ext_generators_s {f g : MulAut (Orientable 1 0)}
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

/-- The first torus generator is not its own inverse. -/
private theorem torus_a_ne_inv_s : a 1 0 0 ≠ (a 1 0 0)⁻¹ := by
  intro h
  have h' := congrArg torusEquiv h
  rw [torusEquiv_a, map_inv, torusEquiv_a] at h'
  have hcoord := congrArg (fun x : Multiplicative (Fin 2 → ℤ) =>
    (Multiplicative.toAdd x) 0) h'
  simp [Pi.single] at hcoord

/-- The quarter turn sends the first torus generator to the inverse of the second. -/
theorem torusTwistS_apply_a :
    torusTwistS (a 1 0 0) = (b 1 0 0)⁻¹ := by
  simp [torusTwistS, MulAut.mul_apply, twistA_a, twistA_b_self, twistB_a_self,
    twistB_inv]

/-- The braid product `A * B⁻¹` sends `a` to `b⁻¹`. -/
private theorem braidProduct_apply_a :
    (twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹) (a 1 0 0) =
      (b 1 0 0)⁻¹ := by
  simp [MulAut.mul_apply, twistA_a, twistA_b_self, twistB_a_self, twistB_inv]

/-- The braid product `A * B⁻¹` sends `b` to `a * b`. -/
private theorem braidProduct_apply_b :
    (twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹) (b 1 0 0) =
      a 1 0 0 * b 1 0 0 := by
  simp [MulAut.mul_apply, twistA_b_self, twistB_b, twistB_inv]

/-- The quarter turn sends the second torus generator to the first. -/
theorem torusTwistS_apply_b :
    torusTwistS (b 1 0 0) = a 1 0 0 := by
  rw [torusTwistS, MulAut.mul_apply, twistA_b_self, map_mul, zpow_one,
    braidProduct_apply_a, braidProduct_apply_b]
  have hcomm : Commute (b 1 0 0)⁻¹ (a 1 0 0) := commute_torus_a_b.symm.inv_left
  rw [← mul_assoc, hcomm.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- The square of the quarter turn inverts the first torus generator. -/
theorem torusTwistS_sq_apply_a :
    (torusTwistS ^ 2) (a 1 0 0) = (a 1 0 0)⁻¹ := by
  rw [pow_two, MulAut.mul_apply, torusTwistS_apply_a, map_inv, torusTwistS_apply_b]

/-- The square of the quarter turn inverts the second torus generator. -/
theorem torusTwistS_sq_apply_b :
    (torusTwistS ^ 2) (b 1 0 0) = (b 1 0 0)⁻¹ := by
  rw [pow_two, MulAut.mul_apply, torusTwistS_apply_b, torusTwistS_apply_a]

/-- The cube of `A * B⁻¹` inverts the first torus generator. -/
private theorem braidProduct_pow_three_apply_a :
    ((twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 3)
        (a 1 0 0) = (a 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add]
  rw [MulAut.mul_apply, pow_one, braidProduct_apply_a]
  have hsq : ((twistA (m := 0) (0 : Fin 1) 1 *
      (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 2) (b 1 0 0) = a 1 0 0 := by
    rw [pow_two, MulAut.mul_apply, braidProduct_apply_b, map_mul, braidProduct_apply_a,
      braidProduct_apply_b]
    have hcomm : Commute (b 1 0 0)⁻¹ (a 1 0 0) := commute_torus_a_b.symm.inv_left
    rw [← mul_assoc, hcomm.eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [map_inv, hsq]

/-- The cube of `A * B⁻¹` inverts the second torus generator. -/
private theorem braidProduct_pow_three_apply_b :
    ((twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 3)
        (b 1 0 0) = (b 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add]
  rw [MulAut.mul_apply, pow_one, braidProduct_apply_b]
  have hsq_a : ((twistA (m := 0) (0 : Fin 1) 1 *
      (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 2) (a 1 0 0) =
        (b 1 0 0)⁻¹ * (a 1 0 0)⁻¹ := by
    rw [pow_two, MulAut.mul_apply, braidProduct_apply_a, map_inv, braidProduct_apply_b,
      mul_inv_rev]
  have hsq_b : ((twistA (m := 0) (0 : Fin 1) 1 *
      (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 2) (b 1 0 0) = a 1 0 0 := by
    rw [pow_two, MulAut.mul_apply, braidProduct_apply_b, map_mul, braidProduct_apply_a,
      braidProduct_apply_b]
    have hcomm : Commute (b 1 0 0)⁻¹ (a 1 0 0) := commute_torus_a_b.symm.inv_left
    rw [← mul_assoc, hcomm.eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [map_mul, hsq_a, hsq_b, mul_assoc, inv_mul_cancel, mul_one]

/-- `S ^ 2` equals `(A * B⁻¹) ^ 3`: both are the central involution `-I`. -/
theorem torusTwistS_sq_eq_braid_cube :
    torusTwistS ^ 2 =
      (twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹) ^ 3 := by
  apply mulAut_ext_generators_s
  · rw [torusTwistS_sq_apply_a, braidProduct_pow_three_apply_a]
  · rw [torusTwistS_sq_apply_b, braidProduct_pow_three_apply_b]

/-- The square of the quarter turn is an involution. -/
theorem torusTwistS_sq_sq : (torusTwistS ^ 2) ^ 2 = 1 := by
  apply mulAut_ext_generators_s
  · rw [pow_two, MulAut.mul_apply, torusTwistS_sq_apply_a, map_inv,
      torusTwistS_sq_apply_a, inv_inv]
    rfl
  · rw [pow_two, MulAut.mul_apply, torusTwistS_sq_apply_b, map_inv,
      torusTwistS_sq_apply_b, inv_inv]
    rfl

/-- `S ^ 4 = 1`. -/
theorem torusTwistS_pow_four : torusTwistS ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, torusTwistS_sq_sq]

/-- `S ^ 2` is not the identity: it inverts `a`, which is not its own inverse. -/
theorem torusTwistS_sq_ne_one : torusTwistS ^ 2 ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : MulAut (Orientable 1 0) => φ (a 1 0 0)) h
  simp only [MulAut.one_apply] at h1
  rw [torusTwistS_sq_apply_a] at h1
  exact torus_a_ne_inv_s h1.symm

/-- **The order of `A * B⁻¹ * A` is four.** -/
theorem orderOf_torusTwistS : orderOf torusTwistS = 4 := by
  have h2 : ¬(torusTwistS ^ (2 : ℕ) ^ (1 : ℕ) = 1) := by
    simpa using torusTwistS_sq_ne_one
  have h4 : torusTwistS ^ (2 : ℕ) ^ (2 : ℕ) = 1 := by
    simpa using torusTwistS_pow_four
  exact orderOf_eq_prime_pow h2 h4

end Orientable

end SurfaceGroup

end TauCeti
