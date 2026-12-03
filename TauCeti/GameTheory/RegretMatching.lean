/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret
import Mathlib.Algebra.BigOperators.Field

/-!
# Regret matching

`TauCeti.rmStrategy` turns cumulative regrets into a mixed strategy by normalizing their
positive parts, with a uniform fallback. `TauCeti.rmRegret` accumulates the instantaneous
regrets of these plays. `TauCeti.rmStrategy_mem_simplex` verifies that the strategy is a
probability vector, and `TauCeti.regret_eq_rmRegret` identifies the recursive state with
`TauCeti.regret`.

## References

* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127–1150, Section 4(c).
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The regret-matching strategy normalizes the positive parts of `R` if their total is positive
and assigns equal weight to all actions if their total is zero. -/
noncomputable def rmStrategy (R : ι → ℝ) : ι → ℝ :=
  if 0 < ∑ a, max (R a) 0 then fun a ↦ max (R a) 0 / ∑ b, max (R b) 0
  else fun _ ↦ 1 / Fintype.card ι

/-- Pointwise evaluation of `rmStrategy` when the positive regrets have positive total. -/
@[simp]
theorem rmStrategy_apply_of_pos (R : ι → ℝ)
    (h : 0 < ∑ a, max (R a) 0) (a : ι) :
    rmStrategy R a = max (R a) 0 / ∑ b, max (R b) 0 := by
  simp [rmStrategy, h]

/-- Pointwise evaluation of `rmStrategy` when the positive regrets have zero total. -/
@[simp]
theorem rmStrategy_apply_of_nonpos (R : ι → ℝ)
    (h : ¬ 0 < ∑ a, max (R a) 0) (a : ι) :
    rmStrategy R a = 1 / Fintype.card ι := by
  simp [rmStrategy, h]

/-- The cumulative regret vector against `u` starts at zero and, after round `t`, adds the payoff
of each action minus the expected payoff under the strategy for the current regret vector. -/
noncomputable def rmRegret (u : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => fun a ↦ rmRegret u t a + (u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t)

/-- Before any play, the cumulative regret vector is zero. -/
@[simp]
theorem rmRegret_zero (u : ℕ → ι → ℝ) : rmRegret u 0 = 0 := by
  rfl

/-- After round `t`, the cumulative regret of `a` increases by the difference between its payoff
and the expected payoff of the regret-matching strategy in that round. -/
theorem rmRegret_succ (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    rmRegret u (t + 1) a = rmRegret u t a + (u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t) := by
  rfl

/-- If there is at least one action, the regret-matching weights for `R` are nonnegative and sum
to one. -/
theorem rmStrategy_mem_simplex [Nonempty ι] (R : ι → ℝ) : rmStrategy R ∈ simplex ι := by
  by_cases h : 0 < ∑ a, max (R a) 0
  · have hsum : ∑ a, max (R a) 0 / (∑ b, max (R b) 0) = 1 :=
      (sum_div _ _ _).symm.trans (div_self h.ne')
    rw [mem_simplex_iff]
    simp only [rmStrategy_apply_of_pos R h]
    exact ⟨fun a ↦ div_nonneg (le_max_right (R a) 0) h.le, hsum⟩
  · have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsum : ∑ _ : ι, (1 : ℝ) = Fintype.card ι := by simp
    rw [mem_simplex_iff]
    simp only [rmStrategy_apply_of_nonpos R h]
    refine ⟨fun _ ↦ div_nonneg zero_le_one hcard.le, ?_⟩
    rw [← sum_div, hsum, div_self hcard.ne']

/-- The regret after `T` rounds of playing regret matching against `u`, evaluated at action `a`,
is the recursively accumulated regret at that action. -/
theorem regret_eq_rmRegret (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    regret (fun t ↦ rmStrategy (rmRegret u t)) u T a = rmRegret u T a := by
  induction T with
  | zero => simp only [regret_zero, rmRegret_zero, Pi.zero_apply]
  | succ t ih => rw [regret_succ, ih, rmRegret_succ]

end TauCeti
