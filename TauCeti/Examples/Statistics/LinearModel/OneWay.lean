/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.LinearModel.OneWay
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Examples: a one-way layout with two groups

Three observations `1, 3, 5` in the groups `{1, 3}` and `{5}`. The group means are `2` and `5`,
the grand mean is `3`, the between-group sum of squares is `6`, the within-group sum of squares
is `2`, and the total sum of squares `8` is their sum. A third group with no observation does
not change these values.
-/

public section

open Finset

namespace TauCeti.Examples.OneWay

/-- The group labels `0, 0, 1` of the three observations, in a type with a third, empty group. -/
def layout : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The first observation is in group `0`. -/
theorem layout_apply_zero : layout 0 = 0 := by
  simp [layout]

/-- The second observation is in group `0`. -/
theorem layout_apply_one : layout 1 = 0 := by
  simp [layout]

/-- The third observation is in group `1`. -/
theorem layout_apply_two : layout 2 = 1 := by
  simp [layout]

/-- The observations `1, 3, 5`. -/
def obs : Fin 3 → ℝ := ![1, 3, 5]

/-- The mean of group `0` is `2`. -/
theorem groupMean_layout_zero : groupMean layout obs 0 = 2 := by
  rw [groupMean_def, sum_filter, card_filter]
  norm_num [Fin.sum_univ_three, layout, obs]

/-- The mean of group `1` is `5`. -/
theorem groupMean_layout_one : groupMean layout obs 1 = 5 := by
  rw [groupMean_def, sum_filter, card_filter]
  norm_num [Fin.sum_univ_three, layout, obs]

/-- The empty group `2` has mean `0`. -/
theorem groupMean_layout_two : groupMean layout obs 2 = 0 :=
  groupMean_eq_zero_of_forall_ne obs (by decide)

/-- The between-group sum of squares is `6`. -/
theorem betweenSS_layout : betweenSS layout obs = 6 := by
  rw [betweenSS_def, Fin.sum_univ_three, layout_apply_zero, layout_apply_one, layout_apply_two,
    groupMean_layout_zero, groupMean_layout_one]
  norm_num [Fin.sum_univ_three, obs]

/-- The within-group sum of squares is `2`. -/
theorem withinSS_layout : withinSS layout obs = 2 := by
  rw [withinSS_def, Fin.sum_univ_three, layout_apply_zero, layout_apply_one, layout_apply_two,
    groupMean_layout_zero, groupMean_layout_one]
  norm_num [obs]

/-- The total sum of squares is `6 + 2 = 8`. -/
theorem sum_sq_sub_mean_obs : ∑ i, (obs i - (∑ l, obs l) / Fintype.card (Fin 3)) ^ 2 = 8 := by
  rw [sum_sq_sub_mean_eq_betweenSS_add_withinSS layout, betweenSS_layout, withinSS_layout]
  norm_num

end TauCeti.Examples.OneWay
