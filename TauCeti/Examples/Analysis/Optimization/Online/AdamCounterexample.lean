/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.Online.AdamCounterexample

/-!
# The Reddi–Kale–Kumar sequence

For `C = 3` the second-moment decay rate of the Reddi–Kale–Kumar counterexample is
`β₂ = 1 / (1 + 3 ^ 2) = 1 / 10`, and the step parameter ranges over `0 ≤ α < √(9 / 10)`. The
second moments of the first block are `v 1 = 81 / 10`, `v 2 = 171 / 100` and `v 3 = 1071 / 1000`,
which are `(1 - β₂) * C ^ 2`, `(1 - β₂) * (2 - β₂)` and `(1 - β₂) * (1 + 2 * β₂ - β₂ ^ 2)`. The
first step moves `x 1 = 1` to `x 2 = 1 - α / √(9 / 10)`, which lies in `(0, 1)` when `α > 0`. The
iterates return to `1` at every round `3 * s + 1`, the regret against `-1` after `3 * n` rounds
is at least `2 * n`, and the average regret does not tend to `0`.

For every `C ≥ 2`, the block of rounds `3 * s + 1`, `3 * s + 2`, `3 * s + 3` contributes
`C - x (3 * s + 2) - x (3 * s + 3) ≥ C - 2` to the loss of the iterates and `-C + 2` to the loss
of `-1`. At `C = 2` the total loss of every point over `3 * n` rounds is `0`, and the regret bound
`(2 * C - 4) * n` is `0`: the construction then says nothing.
-/

open TauCeti.OnlineConvexOptimization Filter Finset Topology

/-- For `C = 3`, the decay rate is `β₂ = 1 / 10` and the bound on the step parameter is
`√(9 / 10)`. -/
example : (1 : ℝ) / (1 + 3 ^ 2) = 1 / 10 ∧ √(1 - 1 / (1 + 3 ^ 2) : ℝ) = √(9 / 10) := by
  constructor <;> norm_num

/-- For `C = 3`, the second moments of the first block are `81 / 10`, `171 / 100` and
`1071 / 1000`. -/
example (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + 3 ^ 2) * v (t - 1) +
      (1 - 1 / (1 + 3 ^ 2)) * reddiGrad 3 t ^ 2) :
    v 1 = 81 / 10 ∧ v 2 = 171 / 100 ∧ v 3 = 1071 / 1000 := by
  have h₁ : v 1 = 81 / 10 := by
    rw [hv 1 le_rfl, Nat.sub_self, hv0, reddiGrad_of_mod_eq_one 3 (by norm_num)]
    norm_num
  have h₂ : v 2 = 171 / 100 := by
    rw [hv 2 (by norm_num), Nat.add_one_sub_one, h₁, reddiGrad_of_mod_ne_one 3 (by norm_num)]
    norm_num
  have h₃ : v 3 = 1071 / 1000 := by
    rw [hv 3 (by norm_num), Nat.add_one_sub_one, h₂, reddiGrad_of_mod_ne_one 3 (by norm_num)]
    norm_num
  exact ⟨h₁, h₂, h₃⟩

/-- For `C = 3` and `0 < α < √(9 / 10)`, the first step of Adam moves `x 1 = 1` to
`x 2 = 1 - α / √(9 / 10)`, strictly inside `(0, 1)`. -/
example {α : ℝ} (hα : 0 < α) (hα' : α < √(9 / 10)) (x v : ℕ → ℝ) (hx1 : x 1 = 1)
    (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + 3 ^ 2) * v (t - 1) +
      (1 - 1 / (1 + 3 ^ 2)) * reddiGrad 3 t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad 3 t / √(v t)))) :
    x 2 = 1 - α / √(9 / 10) ∧ 0 < x 2 ∧ x 2 < 1 := by
  have hv1 : v 1 = 3 ^ 2 * (9 / 10) := by
    rw [hv 1 le_rfl, Nat.sub_self, hv0, reddiGrad_of_mod_eq_one 3 (by norm_num)]
    norm_num
  have hs : 0 < √(9 / 10 : ℝ) := by positivity
  -- The step `α / √1 * 3 / √(v 1)` is `α / √(9 / 10)`, which lies in `(0, 1)`.
  have hstep : α / √(1 : ℕ) * reddiGrad 3 1 / √(v 1) = α / √(9 / 10) := by
    rw [hv1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      reddiGrad_of_mod_eq_one 3 (by norm_num), Nat.cast_one, Real.sqrt_one]
    field_simp
  have hlt : α / √(9 / 10) < 1 := (div_lt_one hs).2 hα'
  have hpos : 0 < α / √(9 / 10) := div_pos hα hs
  have h₂ : x 2 = 1 - α / √(9 / 10) := by
    rw [hx 1 le_rfl, hx1, hstep, min_eq_right (by linarith), max_eq_right (by linarith)]
  exact ⟨h₂, by linarith, by linarith⟩

/-- For `C = 3` and `0 ≤ α < √(9 / 10)`, the iterates of Adam stay in `(0, 1]`, return to `1` at
every round `3 * s + 1`, and their regret against `-1` after `3 * n` rounds is at least `2 * n`;
their average regret does not tend to `0`. -/
example {α : ℝ} (hα : 0 ≤ α) (hα' : α < √(9 / 10)) (x v : ℕ → ℝ) (hx1 : x 1 = 1)
    (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + 3 ^ 2) * v (t - 1) +
      (1 - 1 / (1 + 3 ^ 2)) * reddiGrad 3 t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad 3 t / √(v t)))) :
    (∀ t, 1 ≤ t → 0 < x t ∧ x t ≤ 1) ∧ (∀ s, x (3 * s + 1) = 1) ∧
      (∀ n : ℕ, 2 * n ≤ regret (fun t ↦ reddiLoss 3 (t + 1)) (fun t ↦ x (t + 1)) (3 * n) (-1)) ∧
      ¬Tendsto (fun T : ℕ ↦
        regret (fun t ↦ reddiLoss 3 (t + 1)) (fun t ↦ x (t + 1)) T (-1) / T) atTop (𝓝 0) := by
  have hα₃ : α < √(1 - 1 / (1 + 3 ^ 2)) := by
    rwa [show (1 : ℝ) - 1 / (1 + 3 ^ 2) = 9 / 10 by norm_num]
  refine ⟨(reddi_iterate (by norm_num) hα hα₃ x v hx1 hv0 hv hx).1,
    (reddi_iterate (by norm_num) hα hα₃ x v hx1 hv0 hv hx).2, fun n ↦ ?_,
    reddi_not_tendsto_regret_div (by norm_num) hα hα₃ x v hx1 hv0 hv hx⟩
  linarith [reddi_regret (C := 3) (by norm_num) hα hα₃ x v hx1 hv0 hv hx n]

/-- For every `C ≥ 2`, the block of rounds `3 * s + 1`, `3 * s + 2`, `3 * s + 3` contributes
`C - x (3 * s + 2) - x (3 * s + 3) ≥ C - 2` to the loss of the iterates of Adam and `-C + 2` to
the loss of `-1`. -/
example {C α : ℝ} (hC : 2 ≤ C) (hα : 0 ≤ α) (hα' : α < √(1 - 1 / (1 + C ^ 2)))
    (x v : ℕ → ℝ) (hx1 : x 1 = 1) (hv0 : v 0 = 0)
    (hv : ∀ t, 1 ≤ t → v t = 1 / (1 + C ^ 2) * v (t - 1) +
      (1 - 1 / (1 + C ^ 2)) * reddiGrad C t ^ 2)
    (hx : ∀ t, 1 ≤ t →
      x (t + 1) = max (-1) (min 1 (x t - α / √t * reddiGrad C t / √(v t)))) (s : ℕ) :
    reddiLoss C (3 * s + 1) (x (3 * s + 1)) + reddiLoss C (3 * s + 2) (x (3 * s + 2)) +
        reddiLoss C (3 * s + 3) (x (3 * s + 3)) = C - x (3 * s + 2) - x (3 * s + 3) ∧
      C - 2 ≤ C - x (3 * s + 2) - x (3 * s + 3) ∧
      reddiLoss C (3 * s + 1) (-1) + reddiLoss C (3 * s + 2) (-1) +
        reddiLoss C (3 * s + 3) (-1) = -C + 2 := by
  obtain ⟨hbd, hret⟩ := reddi_iterate hC hα hα' x v hx1 hv0 hv hx
  have h₂ := (hbd (3 * s + 2) (by omega)).2
  have h₃ := (hbd (3 * s + 3) (by omega)).2
  simp only [reddiLoss_eq_mul, reddiGrad_of_mod_eq_one C (t := 3 * s + 1) (by omega),
    reddiGrad_of_mod_ne_one C (t := 3 * s + 2) (by omega),
    reddiGrad_of_mod_ne_one C (t := 3 * s + 3) (by omega), hret s]
  exact ⟨by ring, by linarith, by ring⟩

/-- At `C = 2` every point has total loss `0` over the rounds `1, …, 3 * n`, so every point of
`[-1, 1]` is a best fixed point, and the regret bound `(2 * C - 4) * n` is `0`. -/
example (n : ℕ) (y : ℝ) :
    ∑ t ∈ range (3 * n), reddiLoss 2 (t + 1) y = 0 ∧ (2 * 2 - 4 : ℝ) * n = 0 := by
  rw [sum_range_reddiLoss]
  constructor <;> ring
