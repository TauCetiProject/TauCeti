/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Monoid

/-!
# Inequalities in `ℕ∞`

Depth inequalities for a short exact sequence `0 → A → B → C → 0` bound one depth below by the
minimum of the other two, shifted by one. This file collects the `ℕ∞` arithmetic that combines
such bounds into equalities. It also bounds a sum in `ℕ∞` by testing natural numbers below the
summands.

## Main results

* `ENat.le_of_inf_le_of_inf_le`: if `c ⊓ (b + 1) ≤ a` and `c ⊓ (a + 1) ≤ b`, then `c ≤ a`.
* `ENat.add_succ_eq_of_le_of_le`: the bounds `(b + p) ⊓ (b - 1) ≤ a` and `a + 1 ≤ b` give
  `a + (p + 1) = b + p`.
* `ENat.add_le_iff_forall_natCast`: `a + b ≤ c` if and only if `k + l ≤ c` for all natural numbers
  `k ≤ a` and `l ≤ b`.
-/

public section

namespace ENat

/-- If `c ⊓ (b + 1) ≤ a` and `c ⊓ (a + 1) ≤ b`, then `c ≤ a`. -/
theorem le_of_inf_le_of_inf_le {a b c : ℕ∞} (ha : c ⊓ (b + 1) ≤ a)
    (hb : c ⊓ (a + 1) ≤ b) : c ≤ a := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;>
    induction c using ENat.recTopCoe <;> simp_all <;> norm_cast at * <;> omega

/-- If `(b + p) ⊓ (b - 1) ≤ a` and `a + 1 ≤ b`, then `a + (p + 1) = b + p`. -/
theorem add_succ_eq_of_le_of_le {a b : ℕ∞} {p : ℕ}
    (h₁ : (b + p) ⊓ (b - 1) ≤ a) (h₂ : a + 1 ≤ b) : a + (p + 1 : ℕ) = b + p := by
  induction b using ENat.recTopCoe with
  | top => simp_all
  | coe b =>
    induction a using ENat.recTopCoe with
    | top => simp at h₂
    | coe a =>
      norm_cast at h₂ ⊢
      rcases min_le_iff.mp h₁ with h | h <;> norm_cast at h <;> omega

/-- A sum `a + b` is at most `c` exactly when `k + l ≤ c` for all natural numbers `k ≤ a` and
`l ≤ b`. -/
theorem add_le_iff_forall_natCast {a b c : ℕ∞} :
    a + b ≤ c ↔ ∀ k l : ℕ, (k : ℕ∞) ≤ a → (l : ℕ∞) ≤ b → (k + l : ℕ∞) ≤ c := by
  refine ⟨fun h k l hk hl ↦ (add_le_add hk hl).trans h, fun h ↦ ?_⟩
  cases a with
  | top =>
    rw [top_add, top_le_iff, ENat.eq_top_iff_forall_ge]
    exact fun k ↦ by simpa using h k 0 le_top (by simp)
  | coe a =>
    cases b with
    | top =>
      rw [add_top, top_le_iff, ENat.eq_top_iff_forall_ge]
      exact fun k ↦ by simpa using h 0 k (by simp) le_top
    | coe b => exact h a b le_rfl le_rfl

end ENat
