/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Probability.Process.SkorokhodSpace.ReversedSupremum

/-!
# Borel tests for the zeros of the drawdown of a càdlàg path

The drawdown of a real càdlàg path `x` is `S - x`, where `S = TauCeti.Cadlag.runningSup x` is its
running supremum. Its zeros are the times at which the path is at its supremum. The excursions of a
Lévy process without negative jumps below its supremum are read between these zeros. To define
random times and counts from the zeros, one needs to decide from the path up to time `r'`, and in a
Borel way, whether there is a zero in `[r, r']`.

On paths without negative jumps, this is possible
(`TauCeti.Cadlag.exists_measurableSet_stop_iff_exists_runningSup_eq`): one Borel set `B` of paths,
which depends only on `r` and `r'`, contains the path stopped at `r'` exactly when the drawdown
vanishes somewhere on `[r, r']`. For `r ≤ r'` one can take for `B` the set of paths whose drawdown
has infimum `0` over `[r, r']`, and for `r' < r` the empty set. The infimum is Borel in the path,
being by right-continuity an infimum over countably many times, and it is attained when the path
has no negative jump (`TauCeti.Cadlag.exists_runningSup_eq_iff_sInf_eq_zero`).

The infimum cannot be replaced by the values of the drawdown at rational times, since the only zero
in `[r, r']` can be irrational. On a path with a negative jump, the infimum can be `0` without being
attained.

The zeros of the drawdown differ from the times at which the left limits of the path and of its
running supremum agree only at the countably many times at which one of them jumps. So if the zero
set is Lebesgue-null, so is the set of these times
(`TauCeti.Cadlag.nnvolume_setOf_leftLim_eq_leftLim_runningSup`).

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.2, pp. 20–21, for the excursions of a Lévy process
  without negative jumps below its supremum.
-/

public section

open Function MeasureTheory Set
open scoped NNReal

namespace TauCeti.Cadlag

/-- **Borel test for the zeros of the drawdown.** For all times `r` and `r'` there is one Borel set
`B` of paths such that, for every path `x` without negative jumps, `x` equals its running supremum
at some time of `[r, r']` exactly when the path stopped at `r'` belongs to `B`. For `r' < r` the
interval is empty, and no such stopped path belongs to `B`. -/
theorem exists_measurableSet_stop_iff_exists_runningSup_eq (r r' : ℝ≥0) :
    ∃ B : Set (Cadlag ℝ), MeasurableSet B ∧ ∀ x : Cadlag ℝ, (∀ u : ℝ≥0, leftLim x u ≤ x u) →
      ((∃ u ∈ Icc r r', x.runningSup u = x u) ↔ stop r' x ∈ B) := by
  rcases lt_or_ge r' r with hr | hr
  · exact ⟨∅, .empty, fun x _ ↦ by simp [Icc_eq_empty hr.not_ge]⟩
  -- The drawdown of `y` is the path `reflected (negPath y)`.
  refine ⟨(fun y ↦ (reflected (negPath y)).pathInf r r') ⁻¹' {0},
    ((measurable_pathInf r r').comp (measurable_reflected.comp measurable_negPath))
      (measurableSet_singleton 0), fun x hx ↦ ?_⟩
  have hstop : (reflected (negPath (stop r' x))).pathInf r r' =
      sInf ((fun u ↦ x.runningSup u - x u) '' Icc r r') := by
    rw [pathInf_def]
    refine congrArg sInf (image_congr fun u hu ↦ ?_)
    rw [reflected_negPath_apply, runningSup_stop, stop_apply, stop_apply, min_eq_left hu.2]
  rw [exists_runningSup_eq_iff_sInf_eq_zero hx hr, mem_preimage, hstop, mem_singleton_iff]

/-- If a càdlàg path is at its running supremum only on a Lebesgue-null set of times, then so are
the times at which the left limits of the path and of its running supremum agree: the two sets
differ only at the countably many times at which the path or its running supremum jumps. -/
theorem nnvolume_setOf_leftLim_eq_leftLim_runningSup {x : Cadlag ℝ}
    (hx : nnvolume {s | x.runningSup s = x s} = 0) :
    nnvolume {s | leftLim x s = leftLim x.runningSup s} = 0 := by
  refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null hx
    ((x.countable_setOf_not_continuousAt.union
      x.runningSup.countable_setOf_not_continuousAt).measure_zero nnvolume))
  by_cases hc : ContinuousAt x s ∧ ContinuousAt x.runningSup s
  · left
    rw [mem_ofPred_eq, ← hc.1.continuousWithinAt.leftLim_eq,
      ← hc.2.continuousWithinAt.leftLim_eq, hs.symm]
  · exact .inr (not_and_or.1 hc)

end TauCeti.Cadlag
