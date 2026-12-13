/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Norms of integer powers of units

In a seminormed ring, a unit `u` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹` satisfies `‖uⁿ‖ ≤ rⁿ` for every
nonzero integer `n` (`Units.norm_zpow_le`), by submultiplicativity of the norm applied to `u` or to
`u⁻¹`. The case `n = 0` is excluded because `‖1‖` may exceed `1`.
-/

public section

/-- A unit `u` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹` satisfies `‖uⁿ‖ ≤ rⁿ` for every nonzero integer
`n`. -/
theorem Units.norm_zpow_le {B : Type*} [SeminormedRing B] {u : Bˣ} {r : ℝ} (hu : ‖(u : B)‖ ≤ r)
    (hu' : ‖((u⁻¹ : Bˣ) : B)‖ ≤ r⁻¹) {n : ℤ} (hn : n ≠ 0) : ‖((u ^ n : Bˣ) : B)‖ ≤ r ^ n := by
  rcases n with k | k
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hn rfl)
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) hu k)
  · rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hu' _)
