/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

import TauCeti.Probability.RandomWalk.FirstReturn
import TauCeti.Probability.RandomWalk.Reflection

/-!
# Examples: fluctuations of the simple random walk

Numerical checks of the fluctuation identities for a simple random walk `S n = partialSum ξ n` on
the integers:

* The return probabilities after two, four and six steps are `1 / 2`, `3 / 8` and `5 / 16`.
* Up to time four, the walk reaches level `1` and ends at `0` with probability `1 / 4`, the same
  as ending at `2`; its maximum up to time four is at least `1` with probability `5 / 8`, twice the
  probability `5 / 16` of ending at or above `1` (or strictly above `1`).
* Up to time five, the walk stays strictly positive and ends at `3` with probability `3 / 32`
  (against `5 / 32` for ending at `3`), and stays strictly positive and ends at `1` with
  probability `1 / 16` (against `5 / 16` for ending at `1`).
* The walk avoids zero at times `1, ..., 4` with probability `3 / 8`.
* The first three possible excursion lengths are two, four and six. Their probabilities are the
  successive differences of the return probabilities `1`, `1 / 2`, `3 / 8` and `5 / 16`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, §4.9, (4.9.1)–(4.9.2), Theorems 4.9.1 and 4.9.2, and Lemma 4.9.3.
-/

open Finset MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.RandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The return probabilities after two, four and six steps are `1 / 2`, `3 / 8` and `5 / 16`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | partialSum ξ 2 ω = 0} = 1 / 2 ∧
      P {ω | partialSum ξ 4 ω = 0} = 3 / 8 ∧
      P {ω | partialSum ξ 6 ω = 0} = 5 / 16 := by
  refine ⟨(h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 1).trans ?_,
    (h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 2).trans ?_,
    (h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 3).trans ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

/-- Up to time four, reaching level `1` and ending at `0` has probability `1 / 4`, equal to the
probability of ending at the reflected point `2`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω) ∧ partialSum ξ 4 ω = 0} = 1 / 4 ∧
      P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
  have h2 : P {ω | partialSum ξ 4 ω = 2} = 1 / 4 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 4 1
    rw [show ((4 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) = 2 by norm_num] at hraw
    refine hraw.trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose]
  refine ⟨?_, h2⟩
  have hrefl := h.measure_exists_le_partialSum_and_partialSum_eq 4 1 (b := 0) (by omega)
  norm_num at hrefl
  exact hrefl.trans h2

/-- Up to time four, the maximum of the walk is at least `1` with probability `5 / 8`, the sum of
the probabilities `5 / 16` of ending at or above `1` and strictly above `1`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | ∃ k ≤ 4, (1 : ℤ) ≤ partialSum ξ k ω} = 5 / 8 ∧
      P {ω | (1 : ℤ) ≤ partialSum ξ 4 ω} = 5 / 16 ∧
      P {ω | (1 : ℤ) < partialSum ξ 4 ω} = 5 / 16 := by
  have h2 : P {ω | partialSum ξ 4 ω = 2} = 4 / 16 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 4 1
    norm_num [Nat.choose] at hraw
    exact hraw
  have h4 : P {ω | partialSum ξ 4 ω = 4} = 1 / 16 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 4 0
    rw [show ((4 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = 4 by norm_num] at hraw
    refine hraw.trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose]
  have hunion : P ({ω | partialSum ξ 4 ω = 2} ∪ {ω | partialSum ξ 4 ω = 4}) = 5 / 16 := by
    have hnull : NullMeasurableSet {ω | partialSum ξ 4 ω = 2} P :=
      (h.aemeasurable_partialSum 4).nullMeasurable (measurableSet_singleton 2)
    have hdisj : Disjoint {ω | partialSum ξ 4 ω = 2} {ω | partialSum ξ 4 ω = 4} :=
      Set.disjoint_left.2 fun ω hω2 hω4 ↦ by
        simp only [Set.mem_ofPred_eq] at hω2 hω4
        omega
    rw [measure_union₀' hnull hdisj.aedisjoint, h2, h4, ENNReal.div_add_div_same]
    norm_num
  have hge : P {ω | (1 : ℤ) ≤ partialSum ξ 4 ω} = 5 / 16 := by
    rw [← hunion]
    refine measure_congr ?_
    filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul 4] with ω ⟨j, hj, hS⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hgt : P {ω | (1 : ℤ) < partialSum ξ 4 ω} = 5 / 16 := by
    rw [← hunion]
    refine measure_congr ?_
    filter_upwards [h.ae_exists_partialSum_eq_sub_two_mul 4] with ω ⟨j, hj, hS⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  refine ⟨?_, hge, hgt⟩
  have hmax := h.measure_exists_le_partialSum 4 1
  rw [Nat.cast_one] at hmax
  rw [hmax, hge, hgt, ENNReal.div_add_div_same,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

/-- At time five, the ballot theorem gives positive-path probabilities `3 / 32` for endpoint `3`
(against `5 / 32`) and `1 / 16` for endpoint `1` (against `5 / 16`). -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 3} = 3 / 32 ∧
      P {ω | partialSum ξ 5 ω = 3} = 5 / 32 ∧
      P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 1} = 1 / 16 ∧
      P {ω | partialSum ξ 5 ω = 1} = 5 / 16 := by
  have h3 : P {ω | partialSum ξ 5 ω = 3} = 5 / 32 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 5 1
    norm_num [Nat.choose] at hraw
    exact hraw
  have h1 : P {ω | partialSum ξ 5 ω = 1} = 5 / 16 := by
    have hraw := h.measure_partialSum_eq_sub_two_mul 5 2
    rw [show ((5 : ℕ) : ℤ) - 2 * ((2 : ℕ) : ℤ) = 1 by norm_num] at hraw
    refine hraw.trans ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.choose]
  have hp3 : P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 3} = 3 / 32 := by
    have hbal := h.natCast_mul_measure_forall_pos_and_partialSum_eq 5 3
    rw [Nat.cast_ofNat, Nat.cast_ofNat, h3] at hbal
    refine (ENNReal.mul_right_inj (show (5 : ℝ≥0∞) ≠ 0 by simp)
      (show (5 : ℝ≥0∞) ≠ ∞ by simp)).1 (hbal.trans ?_)
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  have hp1 : P {ω | (∀ j ∈ Icc 1 5, 0 < partialSum ξ j ω) ∧ partialSum ξ 5 ω = 1} = 1 / 16 := by
    have hbal := h.natCast_mul_measure_forall_pos_and_partialSum_eq 5 1
    rw [Nat.cast_ofNat, Nat.cast_one, h1] at hbal
    refine (ENNReal.mul_right_inj (show (5 : ℝ≥0∞) ≠ 0 by simp)
      (show (5 : ℝ≥0∞) ≠ ∞ by simp)).1 (hbal.trans ?_)
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  exact ⟨hp3, h3, hp1, h1⟩

/-- The walk avoids zero at times `1, ..., 4` with probability `3 / 8`. -/
example (h : IsSimpleRandomWalk P ξ) :
    P {ω | ∀ j ∈ Icc 1 4, partialSum ξ j ω ≠ 0} = 3 / 8 := by
  have havoid := h.measure_forall_ne_zero_eq 2
  rw [show 2 * 2 = 4 by norm_num,
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 2] at havoid
  refine havoid.trans ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

/-- The first return times `2`, `4` and `6` have probabilities `1 / 2`, `1 / 8` and `1 / 16`. -/
example (h : IsSimpleRandomWalk P ξ) :
    let R := fun ω ↦ Function.hittingAfter (partialSum ξ · ω) {0} 1
    P {ω | R ω = 2} = 1 / 2 ∧ P {ω | R ω = 4} = 1 / 8 ∧ P {ω | R ω = 6} = 1 / 16 := by
  refine ⟨(h.measure_hittingAfter_zero_eq_two_mul 1).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 2).trans ?_,
    (h.measure_hittingAfter_zero_eq_two_mul 3).trans ?_⟩
  all_goals
    simp only [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div]
    refine ENNReal.sub_eq_of_eq_add (by finiteness) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]

end TauCeti.Examples.RandomWalk
