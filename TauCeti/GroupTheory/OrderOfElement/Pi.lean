/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orders of scalar multiples of normalized monoid-valued functions

If a function into a commutative monoid takes value one at a specified index, a common
power of its scalar multiple is trivial exactly when both factors have trivial powers.
The order is their least common multiple, including order zero for infinite order.
-/

public section

namespace Pi

variable {ι M : Type*} [CommMonoid M] {i₀ : ι}

/-- When `t i₀ = 1`, a power of a scalar multiple is trivial exactly when both factors are. -/
theorem pow_const_mul_eq_one_iff (t : ι → M) (h : t i₀ = 1) (β : M) (k : ℕ) :
    (∀ i, (β * t i) ^ k = 1) ↔ β ^ k = 1 ∧ ∀ i, t i ^ k = 1 := by
  constructor
  · intro hp
    have hβ : β ^ k = 1 := by simpa only [h, mul_one] using hp i₀
    refine ⟨hβ, fun i ↦ ?_⟩
    simpa only [mul_pow, hβ, one_mul] using hp i
  · rintro ⟨hβ, ht⟩ i
    rw [mul_pow, hβ, ht i, one_mul]

/-- When `t i₀ = 1`, the scalar multiple has order the least common multiple of the orders. -/
theorem orderOf_const_mul (t : ι → M) (h : t i₀ = 1) (β : M) :
    orderOf (fun i ↦ β * t i) = Nat.lcm (orderOf β) (orderOf t) := by
  have hp (k : ℕ) :
      (fun i ↦ β * t i) ^ k = 1 ↔ (β, t) ^ k = 1 := by
    simp only [Prod.pow_mk, Prod.mk_eq_one, funext_iff, Pi.pow_apply, Pi.one_apply]
    exact pow_const_mul_eq_one_iff t h β k
  have heq := orderOf_eq_orderOf_iff.mpr hp
  rw [heq, Prod.orderOf]

end Pi
