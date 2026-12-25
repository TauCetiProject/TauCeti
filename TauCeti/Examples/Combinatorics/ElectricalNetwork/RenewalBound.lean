/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.RenewalBound
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell
import Mathlib.Tactic.FinCases

/-!
# The renewal bound on the two-well network

On the network of `TauCeti.Examples.Combinatorics.ElectricalNetwork.TwoWell` the walk from `1`
enters `4` before `0` with probability `1/42`. The capacities are `cap({1}, {4}) = 1/41` and
`cap({1}, {0}) = 1`, so the renewal bound is `1/41`.

* The sets `A` and `B` may meet, and then only the part of `A` outside `B` counts on the left. For
  `A = {0, 4}` and `B = {0}` the probability is still `1/42`.
* If `A` is empty, both sides are `0`.
* If `B` is empty, `cap({1}, B) = 0` and the bound is the junk value `0`, while the walk enters `4`
  with probability `1`: the hypothesis that `B` is nonempty is needed.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkTwoWell

open TauCeti ElectricalNetwork Finset

/-- From `1` the walk enters `4` before `0` with probability `1/42`. -/
theorem hitBefore_twoWell_four_zero : twoWell.hitBefore {4} {0} 1 = 1 / 42 := by
  have h (v : Fin 5) (h4 : v ≠ 4) (h0 : v ≠ 0) :=
    sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {4}) (B := {0}) (x := v)
      (by simpa using h4) (by simpa using h0)
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  simp [Fin.sum_univ_five, twoWell_cond] at h1 h2 h3
  linarith

/-- The capacity between `1` and `4` is `1/41`. -/
theorem capacity_twoWell_one_four : twoWell.capacity {1} {4} = 1 / 41 := by
  have h (v : Fin 5) (h1 : v ≠ 1) (h4 : v ≠ 4) :=
    sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {1}) (B := {4}) (x := v)
      (by simpa using h1) (by simpa using h4)
  have h0 := h 0 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  rw [capacity_singleton_left_eq_sum (by decide)]
  simp [Fin.sum_univ_five, twoWell_cond] at h0 h2 h3 ⊢
  linarith

/-- The capacity between `1` and `0` is `1`. -/
theorem capacity_twoWell_one_zero : twoWell.capacity {1} {0} = 1 := by
  have h (v : Fin 5) (h1 : v ≠ 1) (h0 : v ≠ 0) :=
    sum_cond_mul_hitBefore_sub_eq_zero (N := twoWell) (A := {1}) (B := {0}) (x := v)
      (by simpa using h1) (by simpa using h0)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  rw [capacity_singleton_left_eq_sum (by decide)]
  simp [Fin.sum_univ_five, twoWell_cond] at h2 h3 h4 ⊢
  linarith

/-- **Check:** the renewal bound for `P_1(τ_4 < τ_0) = 1/42` is `(1/41) / 1`. -/
theorem hitBefore_twoWell_le : twoWell.hitBefore {4} {0} 1 ≤ 1 / 41 := by
  simpa [capacity_twoWell_one_four, capacity_twoWell_one_zero] using
    hitBefore_le_capacity_div preconnected_twoWell (singleton_nonempty 0) {4} 1

/-- **Check: `A` may meet `B`.** The vertex `0` in both sets does not change the probability, by
`TauCeti.ElectricalNetwork.hitBefore_sdiff`. -/
theorem hitBefore_twoWell_zero_four_zero : twoWell.hitBefore {0, 4} {0} 1 = 1 / 42 := by
  rw [← hitBefore_sdiff, ← hitBefore_twoWell_four_zero]
  congr 1
  ext v
  fin_cases v <;> simp

/-- **Check: `A` may be empty.** Both sides of the renewal bound are then `0`. -/
theorem hitBefore_empty_left_and_capacity_div (B : Finset (Fin 5)) (y : Fin 5) :
    twoWell.hitBefore (∅ : Finset (Fin 5)) B y = 0 ∧
      twoWell.capacity {y} ∅ / twoWell.capacity {y} B = 0 := by
  simp

/-- **Non-example: `B` empty.** The walk from `1` enters `4` with probability `1`, while the
quotient of the capacities is `0`. -/
theorem capacity_div_lt_hitBefore_twoWell :
    twoWell.capacity {1} {4} / twoWell.capacity {1} ∅ < twoWell.hitBefore {4} ∅ 1 := by
  rw [hitBefore_empty_right ⟨4, rfl, preconnected_twoWell 1 4⟩]
  simp

end TauCeti.Examples.ElectricalNetworkTwoWell
