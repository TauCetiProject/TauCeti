/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# The order-six relation for the product of the two torus Dehn twists

Let `A = twistA 0 1` and `B = twistB 0 1` be the two standard Dehn twists of the torus group
`S⁺(1, 0)`, and let `M = A * B⁻¹`. Under `torusEquiv`, `M` acts on `ℤ²` by the matrix
`!![0, 1; -1, 1]`. Its cube acts by inversion on both generators (`a ↦ a⁻¹`, `b ↦ b⁻¹`, the
central involution `-I`), so `M ^ 3` has order two, `M ^ 6 = 1`, and `M` has order six. This is the
order-six relation of the two standard generators of `SL₂(ℤ) ≅ Mod⁺(T²)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.torusTwistProduct`:
  `twistA 0 1 * (twistB 0 1)⁻¹`.
* `torusTwistProduct_pow_three_apply_a/b`: `(M ^ 3)` inverts both torus generators.
* `torusTwistProduct_pow_three_sq`: `(M ^ 3) ^ 2 = 1`.
* `torusTwistProduct_pow_six`: `M ^ 6 = 1`.
* `torusTwistProduct_pow_three_ne_one`, `torusTwistProduct_pow_two_ne_one`.
* `orderOf_torusTwistProduct`: `orderOf M = 6`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The product `A * B⁻¹` of the two standard torus Dehn twists. -/
def torusTwistProduct : MulAut (Orientable 1 0) :=
  twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹

/-- Two automorphisms of `S⁺(1, 0)` agreeing on the two handle generators are equal. -/
private theorem mulAut_ext_generators_order {f g : MulAut (Orientable 1 0)}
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
private theorem torus_a_ne_inv : a 1 0 0 ≠ (a 1 0 0)⁻¹ := by
  intro h
  have h' := congrArg torusEquiv h
  rw [torusEquiv_a, map_inv, torusEquiv_a] at h'
  have hcoord := congrArg (fun x : Multiplicative (Fin 2 → ℤ) =>
    (Multiplicative.toAdd x) 0) h'
  simp [Pi.single] at hcoord

/-- The two torus generators are distinct. -/
private theorem torus_a_ne_b : a 1 0 0 ≠ b 1 0 0 := by
  intro h
  have h' := congrArg torusEquiv h
  rw [torusEquiv_a, torusEquiv_b] at h'
  have hcoord := congrArg (fun x : Multiplicative (Fin 2 → ℤ) =>
    (Multiplicative.toAdd x) 0) h'
  simp [Pi.single] at hcoord

private theorem torusTwistProduct_apply_a :
    torusTwistProduct (a 1 0 0) = (b 1 0 0)⁻¹ := by
  simp [torusTwistProduct, MulAut.mul_apply, twistA_a, twistA_b_self, twistB_a_self,
    twistB_inv]

private theorem torusTwistProduct_apply_b :
    torusTwistProduct (b 1 0 0) = a 1 0 0 * b 1 0 0 := by
  simp [torusTwistProduct, MulAut.mul_apply, twistA_b_self,
    twistB_b, twistB_inv]

/-- `M ^ 2` sends `a` to `b⁻¹ a⁻¹`. -/
private theorem torusTwistProduct_pow_two_apply_a :
    (torusTwistProduct ^ 2) (a 1 0 0) = (b 1 0 0)⁻¹ * (a 1 0 0)⁻¹ := by
  rw [pow_two, MulAut.mul_apply, torusTwistProduct_apply_a, map_inv,
    torusTwistProduct_apply_b, mul_inv_rev]

/-- `M ^ 2` sends `b` to `a`. -/
private theorem torusTwistProduct_pow_two_apply_b :
    (torusTwistProduct ^ 2) (b 1 0 0) = a 1 0 0 := by
  rw [pow_two, MulAut.mul_apply, torusTwistProduct_apply_b, map_mul,
    torusTwistProduct_apply_a, torusTwistProduct_apply_b]
  have hcomm : Commute (b 1 0 0)⁻¹ (a 1 0 0) := commute_torus_a_b.symm.inv_left
  rw [← mul_assoc, hcomm.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- The cube `M ^ 3` inverts the first torus generator. -/
theorem torusTwistProduct_pow_three_apply_a :
    (torusTwistProduct ^ 3) (a 1 0 0) = (a 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusTwistProduct_apply_a, map_inv, torusTwistProduct_pow_two_apply_b]

/-- The cube `M ^ 3` inverts the second torus generator. -/
theorem torusTwistProduct_pow_three_apply_b :
    (torusTwistProduct ^ 3) (b 1 0 0) = (b 1 0 0)⁻¹ := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, MulAut.mul_apply,
    pow_one, torusTwistProduct_apply_b, map_mul, torusTwistProduct_pow_two_apply_a,
    torusTwistProduct_pow_two_apply_b]
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- The cube of `M` is an involution. -/
theorem torusTwistProduct_pow_three_sq : (torusTwistProduct ^ 3) ^ 2 = 1 := by
  apply mulAut_ext_generators_order
  · rw [pow_two, MulAut.mul_apply, torusTwistProduct_pow_three_apply_a, map_inv,
      torusTwistProduct_pow_three_apply_a, inv_inv]
    rfl
  · rw [pow_two, MulAut.mul_apply, torusTwistProduct_pow_three_apply_b, map_inv,
      torusTwistProduct_pow_three_apply_b, inv_inv]
    rfl

/-- `M ^ 6 = 1`. -/
theorem torusTwistProduct_pow_six : torusTwistProduct ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, torusTwistProduct_pow_three_sq]

/-- `M ^ 3` is not the identity: it inverts `a`, which is not its own inverse. -/
theorem torusTwistProduct_pow_three_ne_one : torusTwistProduct ^ 3 ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : MulAut (Orientable 1 0) => φ (a 1 0 0)) h
  simp only [MulAut.one_apply] at h1
  rw [torusTwistProduct_pow_three_apply_a] at h1
  exact torus_a_ne_inv h1.symm

/-- `M ^ 2` is not the identity: it sends `b` to `a`, and `a ≠ b`. -/
theorem torusTwistProduct_pow_two_ne_one : torusTwistProduct ^ 2 ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : MulAut (Orientable 1 0) => φ (b 1 0 0)) h
  simp only [MulAut.one_apply] at h1
  rw [torusTwistProduct_pow_two_apply_b] at h1
  exact torus_a_ne_b h1

/-- **The order of `A * B⁻¹` is six.** -/
theorem orderOf_torusTwistProduct : orderOf torusTwistProduct = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨torusTwistProduct_pow_six, ?_⟩
  intro m hm hpos
  interval_cases m
  · intro h1
    have h1' : torusTwistProduct = 1 := by simpa using h1
    exact torusTwistProduct_pow_three_ne_one (by simp [h1'])
  · exact torusTwistProduct_pow_two_ne_one
  · exact torusTwistProduct_pow_three_ne_one
  · intro h4
    have h : torusTwistProduct ^ 6 = torusTwistProduct ^ 2 := by
      calc torusTwistProduct ^ 6
          = torusTwistProduct ^ 2 * torusTwistProduct ^ 4 := by
              rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add]
        _ = torusTwistProduct ^ 2 := by rw [h4, mul_one]
    rw [torusTwistProduct_pow_six] at h
    exact torusTwistProduct_pow_two_ne_one h.symm
  · intro h5
    have h : torusTwistProduct ^ 6 = torusTwistProduct := by
      calc torusTwistProduct ^ 6
          = torusTwistProduct ^ 1 * torusTwistProduct ^ 5 := by
              rw [show (6 : ℕ) = 1 + 5 by norm_num, pow_add, pow_one]
        _ = torusTwistProduct := by rw [pow_one, h5, mul_one]
    rw [torusTwistProduct_pow_six] at h
    exact torusTwistProduct_pow_three_ne_one (by simp [← h])

end Orientable

end SurfaceGroup

end TauCeti
