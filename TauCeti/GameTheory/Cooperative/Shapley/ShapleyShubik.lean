/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Shapley.Basic

/-!
# The Shapley–Shubik index

A player satisfies `IsPivotal` in an order when joining their predecessors changes the worth from
zero to one. Using `shapleyValue_eq_sum_marginalVector`, we prove
`shapleyValue_eq_pivotalOrderCount_div_factorial` for monotone binary-valued games.

## References

L. S. Shapley and M. Shubik, *A method for evaluating the distribution of power in a committee
system*, American Political Science Review 48 (1954), 787–792.
-/

public noncomputable section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A player is pivotal in `σ` if the predecessor coalition has worth zero and adding the player
raises its worth to one. -/
def IsPivotal (v : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Prop :=
  v (predecessors σ i) = 0 ∧ v (insert i (predecessors σ i)) = 1

/-- Pivotality in `σ` is equivalent to worth zero before `i` joins and worth one afterward. -/
@[simp]
theorem isPivotal_iff {v : Finset ι → ℝ} {σ : ι ≃ Fin (Fintype.card ι)} {i : ι} :
    IsPivotal v σ i ↔ v (predecessors σ i) = 0 ∧ v (insert i (predecessors σ i)) = 1 := Iff.rfl

open Classical in
/-- The Shapley value of `i` is the fraction of orders in which `i` is pivotal if the game
takes only values zero and one and adding `i` never decreases a coalition's worth.
In particular, this holds for monotone binary-valued games. -/
theorem shapleyValue_eq_pivotalOrderCount_div_factorial {v : Finset ι → ℝ} (i : ι)
    (hv : ∀ S, v S ≤ v (insert i S)) (h01 : ∀ S, v S = 0 ∨ v S = 1) :
    shapleyValue v i =
      ((univ.filter fun σ : ι ≃ Fin (Fintype.card ι) ↦ IsPivotal v σ i).card : ℝ) /
        (Fintype.card ι).factorial := by
  have hmarginal (σ : ι ≃ Fin (Fintype.card ι)) :
      marginalVector v σ i = if IsPivotal v σ i then 1 else 0 := by
    have hle : v (predecessors σ i) ≤ v (insert i (predecessors σ i)) :=
      hv (predecessors σ i)
    rw [marginalVector_apply]
    rcases h01 (predecessors σ i) with hbefore | hbefore <;>
      rcases h01 (insert i (predecessors σ i)) with hafter | hafter
    · simp [hbefore, hafter]
    · simp [hbefore, hafter]
    · rw [hbefore, hafter] at hle
      exact (not_le_of_gt zero_lt_one hle).elim
    · simp [hbefore, hafter]
  rw [shapleyValue_eq_sum_marginalVector]
  simp only [hmarginal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end TauCeti
