/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ENNReal.Inv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Absorbing a loop of two estimates in `ℝ≥0∞`

A priori estimates often come as a loop: a finite quantity `x` is bounded by `L` plus a multiple
`κ T` of a second quantity `T`, while `T` is bounded by `c (N + ε x)`. When `κ c ε ≤ 1/2`, the
contribution of `x` to its own bound is at most half of `x` and can be absorbed
(`ENNReal.le_mul_two_of_le_add_div_two`), so both quantities are bounded by `N` and `L` alone.

## Main declarations

* `ENNReal.le_two_mul_of_le_add_mul_of_le_mul_add`: `x ≤ 2 (L + κ c N)`.
* `ENNReal.le_mul_add_and_le_mul_add_of_le_add_mul`: `x ≤ D (N + L)` and
  `T ≤ c (1 + ε D) (N + L)` for `D = 2 (1 + κ c)`.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {x T L N κ c ε : ℝ≥0∞}

/-- **Absorption of a loop of two estimates.** If `x` is finite, `x ≤ L + κ T`, `T ≤ c (N + ε x)`
and `κ c ε ≤ 1/2`, then `x ≤ 2 (L + κ c N)`. -/
theorem le_two_mul_of_le_add_mul_of_le_mul_add (hx : x ≠ ∞) (h₁ : x ≤ L + κ * T)
    (h₂ : T ≤ c * (N + ε * x)) (hκ : κ * c * ε ≤ 2⁻¹) : x ≤ 2 * (L + κ * c * N) := by
  rw [mul_comm]
  refine le_mul_two_of_le_add_div_two hx ?_
  calc x ≤ L + κ * (c * (N + ε * x)) := h₁.trans (by gcongr)
    _ = L + κ * c * N + κ * c * ε * x := by ring
    _ ≤ L + κ * c * N + 2⁻¹ * x := by gcongr
    _ = L + κ * c * N + x / 2 := by rw [ENNReal.div_eq_inv_mul]

/-- **The two bounds of the absorption.** If `x` is finite, `x ≤ L + κ T`, `T ≤ c (N + ε x)` and
`κ c ε ≤ 1/2`, then `x ≤ D (N + L)` and `T ≤ c (1 + ε D) (N + L)` for `D = 2 (1 + κ c)`. -/
theorem le_mul_add_and_le_mul_add_of_le_add_mul (hx : x ≠ ∞) (h₁ : x ≤ L + κ * T)
    (h₂ : T ≤ c * (N + ε * x)) (hκ : κ * c * ε ≤ 2⁻¹) :
    x ≤ 2 * (1 + κ * c) * (N + L) ∧ T ≤ c * (1 + ε * (2 * (1 + κ * c))) * (N + L) := by
  have hx' : x ≤ 2 * (1 + κ * c) * (N + L) := by
    refine (le_two_mul_of_le_add_mul_of_le_mul_add hx h₁ h₂ hκ).trans ?_
    rw [mul_assoc 2]
    gcongr
    calc L + κ * c * N ≤ (1 + κ * c) * L + (1 + κ * c) * N := by
          gcongr
          · exact le_mul_of_one_le_left' le_self_add
          · exact le_add_self
      _ = (1 + κ * c) * (N + L) := by ring
  refine ⟨hx', h₂.trans ?_⟩
  rw [mul_assoc c]
  gcongr
  calc N + ε * x ≤ (N + L) + ε * (2 * (1 + κ * c) * (N + L)) := by gcongr; exact le_self_add
    _ = (1 + ε * (2 * (1 + κ * c))) * (N + L) := by ring

end ENNReal
