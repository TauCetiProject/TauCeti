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
# Conjugacy of the two cyclic products `A * B` and `B * A`

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`. The cyclic products `A * B` and `B * A` are conjugate:
`B * (A * B) * B⁻¹ = B * A` and `A⁻¹ * (A * B) * A = B * A`. Hence they have the same order
(in particular, the hyperbolic product `A * B` has infinite order exactly when `B * A` does).
On generators, `A * B` acts by `a ↦ a² b`, `b ↦ a b`, while `B * A` acts by `a ↦ b a`,
`b ↦ a b²`; the two actions are exchanged by the cyclic relabelling.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusTwistAB`, `torusTwistBA`: the cyclic products `A * B`,
  `B * A`.
* `torusTwistAB_apply_a/b`, `torusTwistBA_apply_a/b`: their generator images.
* `torusTwistBA_eq_conj_by_B`, `torusTwistBA_eq_conj_by_A_inv`: the conjugating identities.
* `torusTwistAB_conj`: `IsConj (A * B) (B * A)`.
* `orderOf_torusTwistAB_eq_BA`: `orderOf (A * B) = orderOf (B * A)`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The cyclic product `A * B` of the two standard torus Dehn twists. -/
def torusTwistAB : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * twistB (m := 0) (0 : Fin 1) 1

/-- The cyclic product `B * A` of the two standard torus Dehn twists. -/
def torusTwistBA : MulAut (Orientable 1 0) :=
  twistB (m := 0) (0 : Fin 1) 1 * twistA (m := 0) (0 : Fin 1) 1

/-- `A * B` sends the first torus generator `a` to `a ^ 2 * b`. -/
theorem torusTwistAB_apply_a :
    torusTwistAB (a 1 0 0) = a 1 0 0 ^ (2 : ℤ) * b 1 0 0 := by
  calc
    torusTwistAB (a 1 0 0)
        = twistA (m := 0) (0 : Fin 1) 1
            (twistB (m := 0) (0 : Fin 1) 1 (a 1 0 0)) := by
          rw [torusTwistAB, MulAut.mul_apply]
    _ = twistA (m := 0) (0 : Fin 1) 1 (b 1 0 0 * a 1 0 0) := by
          rw [twistB_a_self, zpow_one]
    _ = twistA (m := 0) (0 : Fin 1) 1 (b 1 0 0) *
          twistA (m := 0) (0 : Fin 1) 1 (a 1 0 0) := by
          rw [map_mul]
    _ = (a 1 0 0 * b 1 0 0) * a 1 0 0 := by
          rw [twistA_b_self, zpow_one, twistA_a]
    _ = (a 1 0 0 * a 1 0 0) * b 1 0 0 := by
          rw [mul_assoc, (commute_torus_a_b.symm).eq, ← mul_assoc]
    _ = a 1 0 0 ^ (2 : ℤ) * b 1 0 0 := by
          rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]

/-- `A * B` sends the second torus generator `b` to `a * b`. -/
theorem torusTwistAB_apply_b :
    torusTwistAB (b 1 0 0) = a 1 0 0 * b 1 0 0 := by
  simp [torusTwistAB, MulAut.mul_apply, twistA_b_self, twistB_b]

/-- `B * A` sends the first torus generator `a` to `b * a`. -/
theorem torusTwistBA_apply_a :
    torusTwistBA (a 1 0 0) = b 1 0 0 * a 1 0 0 := by
  simp [torusTwistBA, MulAut.mul_apply, twistA_a, twistB_a_self]

/-- `B * A` sends the second torus generator `b` to `a * b ^ 2`. -/
theorem torusTwistBA_apply_b :
    torusTwistBA (b 1 0 0) = a 1 0 0 * b 1 0 0 ^ (2 : ℤ) := by
  calc
    torusTwistBA (b 1 0 0)
        = twistB (m := 0) (0 : Fin 1) 1
            (twistA (m := 0) (0 : Fin 1) 1 (b 1 0 0)) := by
          rw [torusTwistBA, MulAut.mul_apply]
    _ = twistB (m := 0) (0 : Fin 1) 1 (a 1 0 0 * b 1 0 0) := by
          rw [twistA_b_self, zpow_one]
    _ = twistB (m := 0) (0 : Fin 1) 1 (a 1 0 0) *
          twistB (m := 0) (0 : Fin 1) 1 (b 1 0 0) := by
          rw [map_mul]
    _ = (b 1 0 0 * a 1 0 0) * b 1 0 0 := by
          rw [twistB_a_self, zpow_one, twistB_b]
    _ = (a 1 0 0 * b 1 0 0) * b 1 0 0 := by
          rw [(commute_torus_a_b.symm).eq]
    _ = a 1 0 0 * (b 1 0 0 * b 1 0 0) := by
          rw [mul_assoc]
    _ = a 1 0 0 * b 1 0 0 ^ (2 : ℤ) := by
          rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]

/-- Conjugating `A * B` by `B` gives `B * A`. -/
theorem torusTwistBA_eq_conj_by_B :
    twistB (m := 0) (0 : Fin 1) 1 * torusTwistAB *
        (twistB (m := 0) (0 : Fin 1) 1)⁻¹ = torusTwistBA := by
  rw [torusTwistAB, torusTwistBA]
  group

/-- Conjugating `A * B` by `A⁻¹` gives `B * A`. -/
theorem torusTwistBA_eq_conj_by_A_inv :
    (twistA (m := 0) (0 : Fin 1) 1)⁻¹ * torusTwistAB *
        twistA (m := 0) (0 : Fin 1) 1 = torusTwistBA := by
  rw [torusTwistAB, torusTwistBA]
  group

/-- The cyclic products `A * B` and `B * A` are conjugate. -/
theorem torusTwistAB_conj : IsConj torusTwistAB torusTwistBA := by
  rw [isConj_iff]
  exact ⟨twistB (m := 0) (0 : Fin 1) 1, torusTwistBA_eq_conj_by_B⟩

/-- Conjugate elements have the same order: in particular `A * B` and `B * A` do. -/
theorem orderOf_torusTwistAB_eq_BA :
    orderOf torusTwistAB = orderOf torusTwistBA := by
  rcases isConj_iff.mp torusTwistAB_conj with ⟨c, hc⟩
  have hsem : SemiconjBy c torusTwistAB torusTwistBA := by
    change c * torusTwistAB = torusTwistBA * c
    rw [← hc]
    group
  exact SemiconjBy.orderOf_eq c hsem

end Orientable

end SurfaceGroup

end TauCeti
