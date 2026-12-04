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

In an additive commutative group, the five elements `0, R, -R, n R, -(n R)` with `R ≠ 0` are
pairwise distinct exactly when `R` is killed by none of `2n`, `n - 1` and `n + 1`.

## Main results

* `TauCeti.nodup_zero_self_neg_nsmul_neg_nsmul_iff`: the five elements are pairwise distinct if and
  only if `(2n) R`, `(n - 1) R` and `(n + 1) R` are all nonzero.
-/

public section

namespace TauCeti

/-- In an additive commutative group, the five elements `0, R, -R, n R, -(n R)` with `R ≠ 0` are
pairwise distinct exactly when `R` is killed by none of `2n`, `n - 1` and `n + 1`. -/
theorem nodup_zero_self_neg_nsmul_neg_nsmul_iff {A : Type*} [AddCommGroup A] {R : A} (hR : R ≠ 0)
    (n : ℕ) :
    [0, R, -R, n • R, -(n • R)].Nodup ↔
      (2 * n) • R ≠ 0 ∧ (n - 1) • R ≠ 0 ∧ (n + 1) • R ≠ 0 := by
  rcases n with _ | m
  · simp
  have e₁ : (0 : A) = (m + 1) • R ↔ (m + 1) • R = 0 := eq_comm
  have e₂ : (0 : A) = -((m + 1) • R) ↔ (m + 1) • R = 0 := by rw [eq_comm, neg_eq_zero]
  have e₃ : R = -R ↔ 2 • R = 0 := by rw [eq_neg_iff_add_eq_zero, two_nsmul]
  have e₄ : R = (m + 1) • R ↔ m • R = 0 := by rw [succ_nsmul]; simp
  have e₅ : R = -((m + 1) • R) ↔ (m + 1 + 1) • R = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul']
  have e₆ : -R = (m + 1) • R ↔ (m + 1 + 1) • R = 0 := by rw [neg_eq_iff_eq_neg, e₅]
  have e₇ : -R = -((m + 1) • R) ↔ m • R = 0 := by rw [neg_inj, e₄]
  have e₈ : (m + 1) • R = -((m + 1) • R) ↔ (2 * (m + 1)) • R = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← add_nsmul, two_mul]
  have h₁ : (m + 1) • R = 0 → (2 * (m + 1)) • R = 0 := fun h ↦ by
    rw [mul_nsmul', h, nsmul_zero]
  have h₂ : 2 • R = 0 → (2 * (m + 1)) • R = 0 := fun h ↦ by
    rw [mul_comm, mul_nsmul', h, nsmul_zero]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, Nat.add_sub_cancel, ne_eq,
    Ne.symm hR, zero_eq_neg, hR, not_false_eq_true, true_and]
  clear e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  tauto

end TauCeti
