/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Ring.Nat

/-!
# Distinctness of the points `0, R, -R, n R, -(n R)`

In an additive group, the five elements `0, R, -R, n R, -(n R)` are pairwise distinct exactly when
`R` is killed by none of `2n`, `n - 1` and `n + 1`. The statement is proved multiplicatively, for
`1, R, R⁻¹, Rⁿ, (Rⁿ)⁻¹`, as the group of sections of an elliptic curve over a scheme is written
multiplicatively.

## Main results

* `TauCeti.nodup_one_self_inv_pow_inv_pow_iff`: the five elements `1, R, R⁻¹, Rⁿ, (Rⁿ)⁻¹` are
  pairwise distinct if and only if `R²ⁿ`, `Rⁿ⁻¹` and `Rⁿ⁺¹` are all nontrivial.
* `TauCeti.nodup_zero_self_neg_nsmul_neg_nsmul_iff`: its additive form, the five elements
  `0, R, -R, n R, -(n R)` are pairwise distinct if and only if `(2n) R`, `(n - 1) R` and
  `(n + 1) R` are all nonzero.
-/

public section

namespace TauCeti

/-- In a group, the five elements `1, a, a⁻¹, aⁿ, (aⁿ)⁻¹` are pairwise distinct exactly when none of
`a²ⁿ`, `aⁿ⁻¹` and `aⁿ⁺¹` is trivial. -/
@[to_additive /-- In an additive group, the five elements `0, R, -R, n R, -(n R)` are pairwise
distinct exactly when `R` is killed by none of `2n`, `n - 1` and `n + 1`. -/]
theorem nodup_one_self_inv_pow_inv_pow_iff {G : Type*} [Group G] {R : G} (n : ℕ) :
    [1, R, R⁻¹, R ^ n, (R ^ n)⁻¹].Nodup ↔
      R ^ (2 * n) ≠ 1 ∧ R ^ (n - 1) ≠ 1 ∧ R ^ (n + 1) ≠ 1 := by
  rcases eq_or_ne R 1 with rfl | hR
  · simp
  rcases n with _ | m
  · simp
  have e₁ : 1 = R ^ (m + 1) ↔ R ^ (m + 1) = 1 := eq_comm
  have e₂ : 1 = (R ^ (m + 1))⁻¹ ↔ R ^ (m + 1) = 1 := by rw [eq_comm, inv_eq_one]
  have e₃ : R = R⁻¹ ↔ R ^ 2 = 1 := by rw [eq_inv_iff_mul_eq_one, pow_two]
  have e₄ : R = R ^ (m + 1) ↔ R ^ m = 1 := by rw [pow_succ]; simp
  have e₅ : R = (R ^ (m + 1))⁻¹ ↔ R ^ (m + 1 + 1) = 1 := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ']
  have e₆ : R⁻¹ = R ^ (m + 1) ↔ R ^ (m + 1 + 1) = 1 := by rw [inv_eq_iff_eq_inv, e₅]
  have e₇ : R⁻¹ = (R ^ (m + 1))⁻¹ ↔ R ^ m = 1 := by rw [inv_inj, e₄]
  have e₈ : R ^ (m + 1) = (R ^ (m + 1))⁻¹ ↔ R ^ (2 * (m + 1)) = 1 := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, two_mul]
  have h₁ : R ^ (m + 1) = 1 → R ^ (2 * (m + 1)) = 1 := fun h ↦ by
    rw [pow_mul', h, one_pow]
  have h₂ : R ^ 2 = 1 → R ^ (2 * (m + 1)) = 1 := fun h ↦ by
    rw [pow_mul, h, one_pow]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, Nat.add_sub_cancel, ne_eq,
    Ne.symm hR, one_eq_inv, hR, not_false_eq_true, true_and]
  clear e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  tauto

end TauCeti
