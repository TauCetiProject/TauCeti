/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.FactorComplexity
public import TauCeti.Combinatorics.Words.Occurrence
public import TauCeti.Data.Nat.Periodic.Frequency
import Mathlib.Data.Int.CardIntervalMod

/-!
# Factor counts in periodic words

In a word of positive period `p`, the frequency of a finite word is its number of occurrences
in one period divided by `p`. Only the last incomplete period contributes to the error in a
finite count. When there are `p` distinct factors of a given length, each occurs in exactly one
residue class modulo `p`. This gives exact counts even in the incomplete period.

The starting positions are counted inclusively, as in `Function.occurrenceCount`. In particular,
one period starting at zero ends at position `p - 1`. A factor may cross the end of a period.
-/

public section

open Filter Finset
open scoped Topology

namespace Function.Periodic

variable {β : Type*} {u : ℕ → β} {p n : ℕ}

/-- The successive factors of any fixed length have every period of the word. -/
theorem factor (hu : Periodic u p) (n : ℕ) :
    Periodic (fun i ↦ (List.range n).map fun k ↦ u (i + k)) p := by
  intro i
  exact List.map_congr_left fun k _ ↦ by rw [add_right_comm, hu (i + k)]

/-- If a word of period `p > 0` has `p` factors of length `n`, two such factors coincide
exactly when their starting positions agree modulo `p`. -/
theorem factor_eq_iff_modEq_of_complexity_eq (hu : Periodic u p) (hp : 0 < p)
    (hc : complexity u n = p) (i j : ℕ) :
    (List.range n).map (fun k ↦ u (i + k)) = (List.range n).map (fun k ↦ u (j + k)) ↔
      i ≡ j [MOD p] :=
  (hu.factor n).eq_iff_modEq_of_ncard_range_eq hp ((complexity_def u n).symm.trans hc) i j

variable [DecidableEq β]

/-- The error in predicting occurrences from a single period is bounded by the number of
positions in the final incomplete period. For period zero this reduces to the bound
`occurrenceCount u w N ≤ N + 1`. -/
theorem abs_occurrenceCount_sub_mul_le_mod (hu : Periodic u p)
    (w : List β) (N : ℕ) :
    |(occurrenceCount u w N : ℝ) - (N + 1) * (occurrenceCount u w (p - 1) / (p : ℝ))| ≤
      ((N + 1) % p : ℕ) := by
  obtain rfl | hp := Nat.eq_zero_or_pos p
  · simpa using (Nat.cast_le (α := ℝ)).mpr (occurrenceCount_le u w N)
  have hP := (hu.factor w.length).comp (· = w)
  simpa only [comp_def, occurrenceCount_def, Nat.sub_add_cancel hp, Nat.count_eq_card_filter_range,
    Nat.cast_add, Nat.cast_one] using hP.abs_count_sub_mul_le_mod (K := ℝ) (N + 1)

/-- Occurrence proportions converge to the proportion of starts in a single period. -/
theorem tendsto_occurrenceCount_div (hu : Periodic u p) (hp : 0 < p) (w : List β) :
    Tendsto (fun N : ℕ ↦ (occurrenceCount u w N : ℝ) / (N + 1)) atTop
      (𝓝 ((occurrenceCount u w (p - 1) : ℝ) / p)) := by
  have hP := (hu.factor w.length).comp (· = w)
  simpa only [comp_def, occurrenceCount_def, Nat.sub_add_cancel hp, Nat.count_eq_card_filter_range,
    Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2 (hP.tendsto_count_div hp)

/-- The frequency of a finite word in a periodic word is its count in one period divided by
the period. -/
theorem frequency_eq (hu : Periodic u p) (hp : 0 < p) (w : List β) :
    frequency u w = (occurrenceCount u w (p - 1) : ℝ) / p :=
  frequency_eq_of_tendsto (hu.tendsto_occurrenceCount_div hp w)

/-- In any `p` consecutive positions of a word of period `p`, the number of starts of `w`
is exactly `p` times its frequency. -/
theorem card_filter_Ico_eq_mul_frequency (hu : Periodic u p) (w : List β) (a : ℕ) :
    (#{i ∈ Ico a (a + p) | (List.range w.length).map (fun k ↦ u (i + k)) = w} : ℝ) =
      p * frequency u w := by
  obtain rfl | hp := Nat.eq_zero_or_pos p
  · simp
  have hP : Periodic (fun i ↦ (List.range w.length).map (fun k ↦ u (i + k)) = w) p :=
    (hu.factor w.length).comp (· = w)
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, hu.frequency_eq hp, occurrenceCount_def,
    Nat.sub_add_cancel hp, Nat.count_eq_card_filter_range, mul_div_cancel₀ _ (by positivity)]

/-- With as many distinct factors as positions per period, the count of the factor starting
at `j` is the number of complete periods plus one if its residue occurs in the remainder. -/
theorem occurrenceCount_factor_of_complexity_eq (hu : Periodic u p) (hp : 0 < p)
    (hc : complexity u n = p) (j N : ℕ) :
    occurrenceCount u ((List.range n).map fun k ↦ u (j + k)) N =
      (N + 1) / p + if j % p < (N + 1) % p then 1 else 0 := by
  simp only [occurrenceCount_def, List.length_map, List.length_range,
    hu.factor_eq_iff_modEq_of_complexity_eq hp hc]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp]

/-- When the complexity equals the positive period, all the factors of that length have
frequency `1 / p`. -/
theorem frequency_factor_of_complexity_eq (hu : Periodic u p) (hp : 0 < p)
    (hc : complexity u n = p) (j : ℕ) :
    frequency u ((List.range n).map fun k ↦ u (j + k)) = 1 / (p : ℝ) := by
  rw [hu.frequency_eq hp, hu.occurrenceCount_factor_of_complexity_eq hp hc,
    Nat.sub_add_cancel hp, Nat.div_self hp]
  simp

end Function.Periodic
