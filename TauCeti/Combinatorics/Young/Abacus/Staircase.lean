/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Abacus.Basic
public import TauCeti.Combinatorics.Young.Staircase

/-!
# The staircases are the `2`-cores

The staircase `δ_m = (m - 1, …, 1, 0)` is the diagram `(⊥ : YoungDiagram).addStaircase m`. On the
abacus with `m` beads it occupies the positions `0, 2, …, 2 (m - 1)`, so every bead that can move
down two places is blocked: no rim hook with two cells can be removed. Conversely, a diagram from
which no such rim hook can be removed is a staircase. In other words, the staircases are the
diagrams that are their own `2`-cores.

A `2`-core has no rim hook of any even size, so every rim hook of a staircase has an odd number of
cells.

## Main results

* `YoungDiagram.core_two_addStaircase_bot`: a staircase is its own `2`-core.
* `YoungDiagram.core_two_eq_self_iff`: a diagram is its own `2`-core exactly when it is a
  staircase.
* `YoungDiagram.RemovesHook.odd_of_addStaircase_bot`: the rim hooks of a staircase have odd size.

## References

* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, §2.7, for cores and
  their abacus.
-/

public section

namespace YoungDiagram

variable {μ ν : YoungDiagram} {m p : ℕ}

/-- The rows of a nonempty diagram without a removable rim hook with two cells have, from the last
one up, the lengths `1, 2, 3, …`. -/
private theorem rowLen_add_eq_of_core_two_eq_self (h : core 2 μ = μ) (d : ℕ) :
    ∀ i, 0 < d → i + d = μ.colLen 0 → μ.rowLen i = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd hi
    have hpos : 0 < μ.rowLen i := rowLen_pos_iff.mpr (by omega)
    -- The bead of the row below sits at position `2 (d - 1) - 1`.
    have hnext : 1 < d → μ.betaNumber (μ.colLen 0) (i + 1) = 2 * d - 3 := fun h1 ↦ by
      rw [betaNumber_def, ih (d - 1) (by omega) (i + 1) (by omega) (by omega)]
      omega
    have hlt : 1 < d → μ.betaNumber (μ.colLen 0) (i + 1) < μ.betaNumber (μ.colLen 0) i :=
      fun h1 ↦ μ.betaNumber_lt_betaNumber (Nat.lt_succ_self i) (by omega)
    have hβ := μ.betaNumber_def (μ.colLen 0) i
    by_cases h2 : 2 ≤ μ.betaNumber (μ.colLen 0) i
    · -- The position two below the bead of row `i` is occupied, by the bead of some row `j > i`.
      obtain ⟨j, hj⟩ := mem_betaSet.mp <| (core_eq_self_iff_forall_mem_betaSet le_rfl).mp h
        (μ.betaNumber (μ.colLen 0) i - 2)
        (mem_betaSet.mpr ⟨⟨i, by omega⟩, by dsimp only; omega⟩)
      have hij : i < j := by
        by_contra hij
        have := μ.antitone_betaNumber (μ.colLen 0) (Nat.not_lt.mp hij)
        omega
      have hjrow := ih (μ.colLen 0 - j) (by omega) j (by omega) (by omega)
      rw [betaNumber_def, hjrow] at hj
      omega
    · omega

/-- **A staircase is its own `2`-core**: no rim hook with two cells can be removed from
`(m - 1, …, 1, 0)`. -/
@[simp]
theorem core_two_addStaircase_bot (m : ℕ) :
    core 2 ((⊥ : YoungDiagram).addStaircase m) = (⊥ : YoungDiagram).addStaircase m := by
  have hrows : ((⊥ : YoungDiagram).addStaircase m).colLen 0 ≤ m :=
    rowLen_eq_zero_iff.mp (by simp)
  rw [core_eq_self_iff_forall_mem_betaSet hrows]
  intro x hx
  obtain ⟨i, hi⟩ := mem_betaSet.mp hx
  simp only [betaNumber_def, rowLen_addStaircase, rowLen_bot] at hi
  refine mem_betaSet.mpr ⟨⟨i + 1, by omega⟩, ?_⟩
  simp only [betaNumber_def, rowLen_addStaircase, rowLen_bot]
  omega

/-- **The staircases are the `2`-cores**: no rim hook with two cells can be removed from a diagram
exactly when it is a staircase `(m - 1, …, 1, 0)`. -/
theorem core_two_eq_self_iff :
    core 2 μ = μ ↔ ∃ m, μ = (⊥ : YoungDiagram).addStaircase m := by
  refine ⟨fun h ↦ ⟨μ.colLen 0 + 1, rowLen_injective (funext fun i ↦ ?_)⟩, ?_⟩
  · rw [rowLen_addStaircase, betaNumber_bot]
    rcases lt_or_ge i (μ.colLen 0) with hi | hi
    · rw [rowLen_add_eq_of_core_two_eq_self h (μ.colLen 0 - i) i (by omega) (by omega)]
      omega
    · rw [rowLen_eq_zero_iff.mpr hi]
      omega
  · rintro ⟨m, rfl⟩
    exact core_two_addStaircase_bot m

/-- **Every rim hook of a staircase has an odd number of cells.** -/
theorem RemovesHook.odd_of_addStaircase_bot
    (h : RemovesHook p ((⊥ : YoungDiagram).addStaircase m) ν) : Odd p := by
  by_contra hp
  exact core_eq_self_iff.mp (core_eq_self_of_dvd (core_two_addStaircase_bot m)
    (Nat.not_odd_iff_even.mp hp).two_dvd) ν h

end YoungDiagram
