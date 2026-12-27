/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.OccurrenceTime.CountingPath
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import Mathlib.Dynamics.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Hitting times and gaps of counting paths

For right-continuous natural-valued paths, rational sampling records the first entrance into
each upper ray, even if the path subsequently decreases. This identifies the occurrence times
and interarrival gaps of the path's counting measure with hitting times and their differences.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace IsRightContinuous

variable {N : ℝ≥0 → ℕ}

/-- Occurrence number `n` (starting at zero) is the first hit of level `n + 1` or higher.
The two times agree also when both are infinite. -/
theorem pathOccurrenceTime_eq_hittingAfter (h : IsRightContinuous N) (n : ℕ) :
    pathOccurrenceTime N n = Function.hittingAfter N (Ici (n + 1)) 0 := by
  have hd : DenseRange Real.toNNReal :=
    Function.Surjective.denseRange fun t ↦ ⟨t, Real.toNNReal_coe⟩
  rw [pathOccurrenceTime_def, h.hittingAfter_eq_iInf_of_isOpen (isOpen_discrete _)
    (hd.comp Rat.denseRange_cast (by fun_prop))
    (fun _ he ↦ (Filter.NeBot.ne inferInstance he).elim)]
  -- The two infima use the same order on `ℝ≥0∞` and `WithTop ℝ≥0`.
  simp [iInf_eq_if]
  rfl

/-- If level `n + 1` is reached, the real waiting time at index `n` is the difference of
successive hitting times. The hitting time of level zero is zero, so the first wait is
included. -/
theorem toReal_occurrenceGap_countingPathMeasure (h : IsRightContinuous N) (n : ℕ)
    (hfin : Function.hittingAfter N (Ici (n + 1)) 0 ≠ ⊤) :
    ((countingPathMeasure N).occurrenceGap n).toReal =
      ((Function.hittingAfter N (Ici (n + 1)) 0).untopA : ℝ) -
        ((Function.hittingAfter N (Ici n) 0).untopA : ℝ) := by
  have hf : (countingPathMeasure N).occurrenceTime n ≠ ∞ := by
    rw [occurrenceTime_countingPathMeasure, h.pathOccurrenceTime_eq_hittingAfter]
    -- By definition, `∞ : ℝ≥0∞` is `⊤ : WithTop ℝ≥0`.
    exact hfin
  have he (i : ℕ) (hi : i ≤ n) : ((countingPathMeasure N).occurrenceTime i).toReal =
      ((Function.hittingAfter N (Ici (i + 1)) 0).untopA : ℝ) := by
    have ht := ne_top_of_le_ne_top hf ((countingPathMeasure N).monotone_occurrenceTime hi)
    rw [occurrenceTime_countingPathMeasure, h.pathOccurrenceTime_eq_hittingAfter] at ht ⊢
    -- Read the finite value of `WithTop ℝ≥0` as an extended nonnegative real.
    obtain ⟨t, htime⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← htime, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    exact ENNReal.coe_toReal t
  cases n with
  | zero =>
    rw [Measure.occurrenceGap_zero, he 0 le_rfl,
      Function.hittingAfter_eq_start (mem_Ici.mpr (Nat.zero_le (N 0))),
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, NNReal.coe_zero, sub_zero]
  | succ k =>
    rw [Measure.toReal_occurrenceGap_succ hf, he _ le_rfl, he k (Nat.le_succ k)]

end IsRightContinuous
