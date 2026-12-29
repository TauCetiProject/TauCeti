/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Plancherel
import TauCeti.Combinatorics.Young.Partitions.JackContentSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# Extremal eigenvalues of the random transposition shuffle

For a partition of `n`, the normalized character average of the shuffle is
`(n + 2 C) / n²`, where `C` is the sum of the cell contents. Here we study this expression
in the dominance order. It increases under strict dominance, so the largest value outside
the trivial representation occurs at `(n - 1, 1)` and the smallest value at `(1ⁿ)`.
These values are `1 - 2/n` and its negative for `n ≥ 2`.

We also bound the eigenvalue in terms of the length `l` of the first row of the diagram alone, by
`l / n` (`Nat.Partition.randomTranspositionEigenvalue_le_rowLen_div`) and by
`1 - 2 (n - l) (l + 1) / n²` (`Nat.Partition.randomTranspositionEigenvalue_le_one_sub`). The second
bound is the better one for long first rows, and the first one for short first rows.

## References

* L. Saloff-Coste, *Random walks on finite groups*, 2004, §9.2, p. 327.
-/

public section

open YoungDiagram TauCeti.Nat.Partition TauCeti.Probability

namespace Nat.Partition

variable {n : ℕ} {μ ν : n.Partition}

/-- Strict dominance strictly increases the normalized character average. -/
theorem StrictlyDominates.randomTranspositionEigenvalue_lt (h : μ.StrictlyDominates ν) :
    randomTranspositionEigenvalue ν < randomTranspositionEigenvalue μ := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (strictlyDominates_iff.mp h).2 (Subsingleton.elim _ _)
  rw [randomTranspositionEigenvalue_def, randomTranspositionEigenvalue_def,
    ← jackContentSum_one, ← jackContentSum_one]
  exact add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (h.jackContentSum_lt (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num))
    (by positivity)) _

/-- Dominance orders the eigenvalues of the shuffle. -/
theorem Dominates.randomTranspositionEigenvalue_le (h : μ.Dominates ν) :
    randomTranspositionEigenvalue ν ≤ randomTranspositionEigenvalue μ := by
  rcases eq_or_ne μ ν with rfl | hne
  · exact le_rfl
  · exact (strictlyDominates_iff.mpr ⟨h, hne⟩).randomTranspositionEigenvalue_lt.le

/-- Conjugating the partition reflects the eigenvalue about the holding probability. -/
@[simp]
theorem randomTranspositionEigenvalue_conjugate (μ : n.Partition) :
    randomTranspositionEigenvalue μ.conjugate = 2 / n - randomTranspositionEigenvalue μ := by
  rw [randomTranspositionEigenvalue_def,
    randomTranspositionEigenvalue_def, ofPartition_conjugate, sum_cells_transpose]
  simp only [cellContent_swap, Finset.sum_neg_distrib, Int.cast_neg]
  simp only [div_eq_mul_inv]
  ring

end Nat.Partition

namespace TauCeti.Probability

/-- The eigenvalue of the standard representation of the symmetric group. -/
@[simp]
theorem randomTranspositionEigenvalue_singletonSecondRow (m : ℕ) :
    randomTranspositionEigenvalue (singletonSecondRow m) = 1 - 2 / ((m : ℝ) + 2) := by
  have h : (ofPartition (singletonSecondRow m)).colLen 0 ≤ 2 := by
    rw [colLen_zero_ofPartition, singletonSecondRow_parts]; simp
  rw [randomTranspositionEigenvalue_def, ← jackContentSum_one, jackContentSum_eq_sum_fin _ _ h]
  simp only [Fin.sum_univ_two, rowLen_ofPartition, sort_parts_singletonSecondRow]
  simp [List.getD, Nat.cast_choose_two]
  field_simp
  ring

end TauCeti.Probability

namespace Nat.Partition

variable {n : ℕ} {μ : n.Partition}

/-- The lower bound attained by the sign representation for a nonempty deck. -/
theorem le_randomTranspositionEigenvalue (μ : n.Partition) :
    2 / (n : ℝ) - 1 ≤ randomTranspositionEigenvalue μ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [randomTranspositionEigenvalue_def]
  have : NeZero n := ⟨hn⟩
  rw [← randomTranspositionEigenvalue_ones]
  exact μ.dominates_ones.randomTranspositionEigenvalue_le

/-- The eigenvalue at `(n - 1, 1)` bounds every nontrivial eigenvalue from above. -/
theorem randomTranspositionEigenvalue_le (h : μ ≠ indiscrete n) :
    randomTranspositionEigenvalue μ ≤ 1 - 2 / (n : ℝ) := by
  match n with
  | 0 | 1 => exact (h (Subsingleton.elim _ _)).elim
  | m + 2 =>
    have hd : (singletonSecondRow m).Dominates μ :=
      (dominates_iff_ne_indiscrete_of_parts_eq_pair (by simp)).mpr h
    simpa using hd.randomTranspositionEigenvalue_le

/-- The sharp bound on the absolute value of a nontrivial eigenvalue. -/
theorem abs_randomTranspositionEigenvalue_le (h : μ ≠ indiscrete n) :
    |randomTranspositionEigenvalue μ| ≤ 1 - 2 / (n : ℝ) := by
  exact abs_le.mpr ⟨by rw [neg_sub]; exact le_randomTranspositionEigenvalue μ,
    randomTranspositionEigenvalue_le h⟩

/-- The eigenvalue at a partition of `n` with first row of length `l` is at most `l / n`. -/
theorem randomTranspositionEigenvalue_le_rowLen_div (μ : n.Partition) :
    randomTranspositionEigenvalue μ ≤ (ofPartition μ).rowLen 0 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [randomTranspositionEigenvalue_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := (ofPartition μ).two_mul_jackContentSum_le (zero_le_one (α := ℝ))
  have hl : 1 ≤ (ofPartition μ).rowLen 0 := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, rowLen_ofPartition_pos_iff,
      Multiset.card_pos]
    rintro h0
    simpa [h0, hn.ne] using μ.parts_sum
  rw [card_ofPartition, jackContentSum_one, one_mul, Nat.cast_mul, Nat.cast_sub hl,
    Nat.cast_one] at h
  rw [randomTranspositionEigenvalue_def, ← sub_nonneg]
  field_simp
  linarith

/-- The eigenvalue at a partition of `n` with first row of length `l` is at most
`1 - 2 (n - l) (l + 1) / n²`. Equality holds at `(n)` and at `(n - 1, 1)`. -/
theorem randomTranspositionEigenvalue_le_one_sub (μ : n.Partition) :
    randomTranspositionEigenvalue μ ≤
      1 - 2 * (n - (ofPartition μ).rowLen 0) * ((ofPartition μ).rowLen 0 + 1) / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [randomTranspositionEigenvalue_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := (ofPartition μ).two_mul_jackContentSum_le_of_dropRows (zero_le_one (α := ℝ))
  have hcard := (ofPartition μ).card_eq_sum_range_rowLen_add_card_dropRows 1
  rw [card_ofPartition, Finset.sum_range_one] at hcard
  have hcard' : (n : ℝ) = (ofPartition μ).rowLen 0 + ((ofPartition μ).dropRows 1).card := by
    exact_mod_cast hcard
  have hpred (a : ℕ) : ((a * (a - 1) : ℕ) : ℝ) = a * (a - 1) := by
    rcases a with _ | a <;> simp
  rw [jackContentSum_one, one_mul, Nat.cast_add, hpred, hpred] at h
  rw [randomTranspositionEigenvalue_def, ← sub_nonneg]
  field_simp
  rw [hcard']
  nlinarith

end Nat.Partition
