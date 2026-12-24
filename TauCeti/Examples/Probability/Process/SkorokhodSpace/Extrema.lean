/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.Concat

/-!
# Checks: running suprema and largest jumps of càdlàg paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Extrema` on
explicit real step paths:

* the running supremum of `1_{[1, ∞)} - 1_{[2, ∞)}` is `1_{[1, ∞)}`;
* the largest jump of `1_{[1, ∞)} + 2 · 1_{[2, ∞)}` on `[0, 3]` is `2`, and a downward jump at the
  horizon counts with its absolute value: that of `-1_{[1, ∞)}` on `[0, 1]` is `1`;
* the running supremum and the largest jump at time `1` are not continuous at `1_{[1, ∞)}`, which
  jumps at `1`: the paths `1_{[1 + 1 / (n + 1), ∞)}` converge to it, but both functionals vanish
  along the sequence and are `1` at the limit.
-/

open Filter Function Set TauCeti.Cadlag
open TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

public noncomputable section

namespace TauCeti.Examples.CadlagExtrema

/-- The path `1_{[a, ∞)}` is nondecreasing, so it is its own running supremum. -/
theorem runningSup_unitStep (a : ℝ≥0) : (unitStep a).runningSup = unitStep a :=
  (runningSup_eq_self_iff _).2 fun s t hst ↦ by
    simp only [unitStep_apply]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans hst) h2 | norm_num

-- The running supremum of `1_{[1, ∞)} - 1_{[2, ∞)}`, which is `1_{[1, ∞)}` before the time `2` and
-- `0` from then on, is `1_{[1, ∞)}`.
example : (concat 2 (unitStep 1) (const 0)).runningSup = unitStep 1 := by
  ext t
  refine le_antisymm ((runningSup_le_iff _).2 fun s hs ↦ ?_) ?_
  · rw [concat_apply]
    simp only [unitStep_apply]
    split_ifs with h1 h2 h3 h3 <;> first | exact absurd (h2.trans hs) h3 | norm_num
  · rw [unitStep_apply]
    split_ifs with h
    · refine le_trans ?_ (le_runningSup _ h)
      simp [unitStep_apply]
    · refine le_trans ?_ (le_runningSup _ (zero_le (a := t)))
      simp [unitStep_apply]

/-- The path `1_{[1, ∞)} + 2 · 1_{[2, ∞)}`. -/
def twoSteps : Cadlag ℝ := concat 2 (unitStep 1) (const 3)

/-- The values of `1_{[1, ∞)} + 2 · 1_{[2, ∞)}`. -/
theorem twoSteps_apply (t : ℝ≥0) :
    twoSteps t = (if 1 ≤ t then 1 else 0) + 2 * if 2 ≤ t then 1 else 0 := by
  rcases lt_or_ge t 2 with h | h
  · simp [twoSteps, unitStep_apply, h, not_le.2 h]
  · norm_num [twoSteps, h, one_le_two.trans h]

-- The largest jump of `1_{[1, ∞)} + 2 · 1_{[2, ∞)}` on `[0, 3]` is `2`, at the time `2`.
example : twoSteps.maxJump 3 = 2 := by
  have h2 : twoSteps.jumpSize 2 = 2 := by
    have hlim : Tendsto (unitStep 1) (𝓝[<] 2) (𝓝 (unitStep 1 2)) :=
      (continuousAt_unitStep one_lt_two.ne').tendsto.mono_left nhdsWithin_le_nhds
    rw [twoSteps, jumpSize_concat_of_tendsto two_pos hlim, unitStep_apply, ite_eq_left one_le_two,
      Cadlag.const_apply]
    norm_num [Real.dist_eq]
  -- The jump at a time `t` just before which the path has the constant value `c`.
  have key {s t : ℝ≥0} {c : ℝ} (hst : s < t) (h : ∀ u, s ≤ u → u < t → twoSteps u = c) :
      twoSteps.jumpSize t = |c - twoSteps t| := by
    rw [← Real.dist_eq]
    refine jumpSize_eq_dist_of_tendsto (pos_of_gt hst) (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [Ico_mem_nhdsLT hst] with u hu using h u hu.1 hu.2
  refine le_antisymm (maxJump_le_iff.2 fun t _ ↦ ?_) ?_
  · rcases eq_zero_or_pos t with rfl | h0
    · simp
    rcases le_or_gt t 1 with h1 | h1
    · rw [key (c := 0) h0 fun u _ hu ↦ by
        have hu1 := hu.trans_le h1
        simp [twoSteps_apply, not_le.2 hu1, not_le.2 (hu1.trans one_lt_two)], twoSteps_apply,
        ite_eq_right (not_le.2 (h1.trans_lt one_lt_two))]
      split_ifs <;> norm_num
    rcases lt_trichotomy t 2 with ht | rfl | ht
    · rw [key (c := 1) h1 fun u hu hut ↦ by simp [twoSteps_apply, hu, hut.trans ht]]
      norm_num [twoSteps_apply, h1.le, not_le.2 ht]
    · exact h2.le
    · rw [key (c := 3) ht fun u hu _ ↦ by norm_num [twoSteps_apply, hu, one_le_two.trans hu]]
      norm_num [twoSteps_apply, h1.le, ht.le]
  · exact h2.symm.trans_le (le_maxJump twoSteps (by norm_num))

-- The single downward jump of `-1_{[1, ∞)}`, at the horizon `1`, has size `1`.
example : (concat 1 (const (0 : ℝ)) (const (-1))).maxJump 1 = 1 := by
  set x := concat 1 (const (0 : ℝ)) (const (-1))
  have h0 : ∀ u < 1, x u = 0 := fun u hu ↦ by simp [x, hu]
  have h1 : x.jumpSize 1 = 1 := by
    simp [x, jumpSize_concat_of_tendsto one_pos (tendsto_const_nhds (x := (0 : ℝ)).congr
      fun _ ↦ (const_apply _ _).symm)]
  refine le_antisymm (maxJump_le_iff.2 fun t ht ↦ ?_) (h1.symm.trans_le (le_maxJump x le_rfl))
  rcases ht.lt_or_eq with ht | rfl
  · have : ContinuousAt x t := (continuousAt_const (y := (0 : ℝ))).congr <| by
      filter_upwards [Iio_mem_nhds ht] with u hu using (h0 u hu).symm
    rw [(jumpSize_eq_zero_iff x t).2 this]
    exact zero_le_one
  · exact h1.le

-- The running supremum at time `1` is not continuous at `1_{[1, ∞)}`, which jumps at `1`.
example : ¬ContinuousAt (fun x : Cadlag ℝ ↦ x.runningSup 1) (unitStep 1) := by
  intro h
  simpa [comp_def, runningSup_unitStep, unitStep_apply] using
    h.tendsto.comp (tendsto_unitStep one_pos)

/-- For `a > 0`, the largest jump of `1_{[a, ∞)}` on `[0, T]` is `1` if `a ≤ T` and `0`
otherwise. -/
theorem maxJump_unitStep {a : ℝ≥0} (ha : 0 < a) (T : ℝ≥0) :
    (unitStep a).maxJump T = if a ≤ T then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm (maxJump_le_iff.2 fun t _ ↦ ?_) ?_
    · rw [jumpSize_unitStep ha]
      split_ifs <;> norm_num
    · simpa [jumpSize_unitStep ha] using le_maxJump (unitStep a) h
  · refine le_antisymm (maxJump_le_iff.2 fun t ht ↦ ?_) (maxJump_nonneg _ _)
    rw [jumpSize_unitStep ha, ite_eq_right (ne_of_lt (ht.trans_lt (not_le.1 h)))]

-- Nor is the largest jump up to time `1`. It is only upper semicontinuous there.
example : ¬ContinuousAt (fun x : Cadlag ℝ ↦ x.maxJump 1) (unitStep 1) := by
  intro h
  have hpos (n : ℕ) : 0 < 1 + 1 / ((n : ℝ≥0) + 1) := by positivity
  simpa [comp_def, maxJump_unitStep, hpos] using h.tendsto.comp (tendsto_unitStep one_pos)

end TauCeti.Examples.CadlagExtrema
