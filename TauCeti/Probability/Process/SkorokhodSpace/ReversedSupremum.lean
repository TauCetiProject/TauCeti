/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Path.Inf
public import TauCeti.Probability.Process.SkorokhodSpace.Reversal
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup

/-!
# Records of a reversed càdlàg path

Reversing a path at time `t` exchanges its future infimum with the running supremum of
the reversed path. For `0 < s < t`, the closed interval `[s,t]` corresponds to the
*left limit* of the supremum at `t - s`. Including the value at `t - s` also tests the original
left limit at `s`. The record jump measures the part of the jump at `s` that survives
until `t`, the weight in the atomic exploration measure.

The reversal starts at the jump at `t`. We assume only that this jump is nonnegative,
so that the endpoint value `x t` cannot lower the preceding infimum.

At the reversal time itself, a path starting at `0` without a negative jump at `t` has reversed
running supremum `x t - inf_{[0,t]} x` (`TauCeti.Cadlag.runningSup_reverseAt_self`). Stopping a
path at `t` stops its running supremum there (`TauCeti.Cadlag.runningSup_stop`), so the reversed
path and the stopped path, which have the same law for a Lévy process, both carry the pair of the
running supremum and the value at `t`: this is how the supremum of a Lévy process at a fixed time
is compared with its infimum.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), §1.2, equations (1.9)–(1.10) and §3.1, equation (3.1).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable {x : Cadlag ℝ} {s t : ℝ≥0}

/-- Just before reversed time `t - s`, the running supremum is the drop from the terminal
value to the infimum over `[s,t]`. This includes the case `s = 0` even for paths starting
away from zero. -/
theorem leftLim_runningSup_reverseAt (ht : leftLim x t ≤ x t) (hst : s < t) :
    leftLim (reverseAt t x).runningSup (t - s) = x t - x.pathInf s t := by
  have hp := tsub_pos_of_lt hst
  have : (𝓝[<] (t - s)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto ((reverseAt t x).runningSup.isCadlag.tendsto_nhdsLT_leftLim _)
      ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine (runningSup_le_iff _).2 fun v hv ↦ ?_
    have hvs : v < t - s := hv.trans_lt hu
    have hsv := lt_tsub_comm.mp hvs
    rw [reverseAt_apply_of_lt _ (hvs.trans_le tsub_le_self)]
    have : (𝓝[<] (t - v)).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsv⟩
    refine sub_le_sub_left (ge_of_tendsto (x.isCadlag.tendsto_nhdsLT_leftLim (t - v)) ?_) _
    filter_upwards [Ioo_mem_nhdsLT hsv] with r hr
    exact x.pathInf_le hr.1.le (hr.2.le.trans tsub_le_self)
  · rw [sub_le_comm, le_pathInf_iff _ hst.le]
    intro r hsr hrt
    rw [sub_le_comm]
    rcases hrt.lt_or_eq with hr | he
    · have h := (reverseAt t x).leftLim_le_leftLim_runningSup (t - r)
      rw [leftLim_reverseAt_of_le _ (tsub_pos_of_lt hr) tsub_le_self,
        tsub_tsub_cancel_of_le hr.le] at h
      exact h.trans ((reverseAt t x).monotone_runningSup.leftLim (tsub_le_tsub_left hsr t))
    · subst r
      have h := (reverseAt t x).self_le_runningSup 0
      rw [reverseAt_apply_of_lt _ ((zero_le : 0 ≤ s).trans_lt hst), tsub_zero] at h
      exact (sub_le_sub_left ht _).trans
        (h.trans ((reverseAt t x).monotone_runningSup.le_leftLim hp))

/-- The signed excess over the previous reversed record is positive exactly at ancestral
times, where the left limit lies strictly below the future infimum. -/
theorem reverseAt_sub_leftLim_runningSup (ht : leftLim x t ≤ x t) (hs : 0 < s) (hst : s < t) :
    reverseAt t x (t - s) - leftLim (reverseAt t x).runningSup (t - s) =
      x.pathInf s t - leftLim x s := by
  rw [leftLim_runningSup_reverseAt ht hst, reverseAt_apply_of_lt _ (tsub_lt_self (hs.trans hst) hs),
    tsub_tsub_cancel_of_le hst.le, sub_sub_sub_cancel_left]

/-- At an interior time the drawdown of the reversal is the positive part of the excess
of the original left limit over the future infimum. -/
theorem runningSup_reverseAt_sub_reverseAt (ht : leftLim x t ≤ x t) (hs : 0 < s) (hst : s < t) :
    (reverseAt t x).runningSup (t - s) - reverseAt t x (t - s) =
      max (leftLim x s - x.pathInf s t) 0 := by
  rw [runningSup_eq_max_leftLim, ← max_sub_sub_right, sub_self, ← neg_sub,
    reverseAt_sub_leftLim_runningSup ht hs hst, neg_sub]

/-- The record jump of the reversed path at an interior time is the surviving ancestral
weight of the corresponding jump of the original path. -/
theorem runningSup_reverseAt_sub_leftLim_runningSup
    (ht : leftLim x t ≤ x t) (hs : 0 < s) (hst : s < t) :
    (reverseAt t x).runningSup (t - s) - leftLim (reverseAt t x).runningSup (t - s) =
      max (x.pathInf s t - leftLim x s) 0 := by
  rw [runningSup_eq_max_leftLim, ← max_sub_sub_right, sub_self,
    reverseAt_sub_leftLim_runningSup ht hs hst, max_comm]

/-- **The reversed supremum at the reversal time.** Reversed at `t`, a path starting at `0`
without a negative jump at `t` has running supremum `x t - inf_{[0,t]} x` at `t`. -/
theorem runningSup_reverseAt_self (ht : leftLim x t ≤ x t) (h0 : x 0 = 0) :
    (reverseAt t x).runningSup t = x t - x.pathInf 0 t := by
  rcases eq_zero_or_pos t with rfl | htpos
  · simp [h0]
  have h := leftLim_runningSup_reverseAt ht htpos
  rw [tsub_zero] at h
  rw [runningSup_eq_max_leftLim, h, reverseAt_apply_of_ge _ le_rfl, max_eq_left]
  linarith [x.pathInf_le le_rfl (zero_le : 0 ≤ t)]

/-- Stopping a path at `t` stops its running supremum at `t`. -/
@[simp]
theorem runningSup_stop : (stop t x).runningSup = stop t x.runningSup := by
  ext s
  rw [stop_apply]
  refine le_antisymm ((runningSup_le_iff _).2 fun u hu ↦ ?_)
    ((runningSup_le_iff _).2 fun u hu ↦ ?_)
  · rw [stop_apply]
    exact x.le_runningSup (min_le_min_right t hu)
  · have h := (stop t x).le_runningSup (hu.trans (min_le_left s t))
    rwa [stop_apply, min_eq_left (hu.trans (min_le_right s t))] at h

end TauCeti.Cadlag
