/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Regret matching

`TauCeti.rmStrategy` normalizes the positive parts of the regret scores, with a uniform
fallback when no score is positive. This is the update rule used in no-regret learning via regret
matching. `TauCeti.rmStrategy_mem_simplex` shows that it yields a mixed strategy on any finite
nonempty action type.

## References

* S. Hart and A. Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
  (2000), Section 4(c).
-/

public section

open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The regret-matching strategy for scores `R`: play proportionally to `(R i)⁺` when their
sum is positive, and uniformly otherwise. -/
noncomputable def rmStrategy (R : ι → ℝ) (i : ι) : ℝ :=
  if 0 < ∑ j, (R j)⁺ then (R i)⁺ / ∑ j, (R j)⁺ else (Fintype.card ι : ℝ)⁻¹

/-- The probability of action `i` under `rmStrategy R` is its normalized positive regret,
or the uniform weight if the total positive regret vanishes. -/
theorem rmStrategy_eq_ite (R : ι → ℝ) (i : ι) :
    rmStrategy R i = if 0 < ∑ j, (R j)⁺ then (R i)⁺ / ∑ j, (R j)⁺
      else (Fintype.card ι : ℝ)⁻¹ := (rfl)

/-- When the total positive regret is positive, `rmStrategy R` plays in proportion to it. -/
@[simp]
theorem rmStrategy_of_pos {R : ι → ℝ} (h : 0 < ∑ j, (R j)⁺) (i : ι) :
    rmStrategy R i = (R i)⁺ / ∑ j, (R j)⁺ :=
  (rmStrategy_eq_ite R i).trans (ite_eq_left h)

/-- The total positive regret is positive exactly when some action has positive regret. -/
theorem sum_posPart_pos_iff (R : ι → ℝ) : 0 < ∑ j, (R j)⁺ ↔ ∃ j, 0 < R j := by
  simpa only [Finset.mem_univ, true_and, posPart_pos_iff] using
    (Finset.sum_pos_iff_of_nonneg (s := Finset.univ) (fun j _ ↦ posPart_nonneg (R j)))

/-- When every regret score is nonpositive, `rmStrategy R` assigns equal weight to all actions. -/
@[simp]
theorem rmStrategy_of_forall_nonpos {R : ι → ℝ} (h : ∀ j, R j ≤ 0) :
    rmStrategy R = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  have hn : ¬ 0 < ∑ j, (R j)⁺ := by
    simpa only [sum_posPart_pos_iff, not_exists, not_lt] using h
  funext i
  exact (rmStrategy_eq_ite R i).trans (ite_eq_right hn)

/-- On a nonempty finite action type, `rmStrategy R` is a point of `simplex ι`. -/
theorem rmStrategy_mem_simplex [Nonempty ι] (R : ι → ℝ) : rmStrategy R ∈ simplex ι := by
  by_cases h : 0 < ∑ i, (R i)⁺
  · rw [mem_simplex_iff]
    simp only [rmStrategy_of_pos h]
    refine ⟨fun i ↦ div_nonneg (posPart_nonneg (R i)) h.le, ?_⟩
    rw [← Finset.sum_div, div_self h.ne']
  · have hn : ∀ j, R j ≤ 0 := by
      simpa only [sum_posPart_pos_iff, not_exists, not_lt] using h
    rw [rmStrategy_of_forall_nonpos hn]
    exact const_inv_card_mem_simplex

end TauCeti
