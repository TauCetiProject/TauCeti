/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Probability.Process.SkorokhodSpace.Filtration
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.Topology

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.ZeroOneLaw
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.HittingTime.InverseClock
import TauCeti.Probability.Process.HittingTime.Shift
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.Process.SkorokhodSpace.Continuous
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Topology.Order.LeftRight

/-!
# First-passage times of real càdlàg paths

For a level `a : ℝ` and a real càdlàg path `x`, the *first-passage time*
`TauCeti.Cadlag.firstPassage a x ∈ [0, ∞]` is the infimum of the times `t` at which `x t > a`,
and `∞` when the path never exceeds `a`. It is the first time the path passes strictly above
the level; applied to `-x`, it is the first time `x` passes strictly below `-a`, which is how
first passage below a level and the inverse of a running infimum are read for processes without
negative jumps.

The passage time is defined for every path and every level, and its value at a path depends on
the path only through its running supremum (`TauCeti.Cadlag.firstPassage_runningSup`). At a finite
passage time the path is at least the level, by right continuity, but it need not exceed it. It is
equal to the level there if it starts at most at the level and does not jump upwards at that time.
At the passage time the path always equals its running supremum.

The passage time is a Borel function on the Skorokhod space, and a stopping time for the
right-continuous hull of every filtration to which the coordinate process is adapted; the same holds
for the passage time of a random càdlàg path adapted to a filtration. As a
functional on the Skorokhod space with its J1 topology, it is upper semicontinuous at every path,
like the hitting time of any open set, and continuous exactly at the paths whose supremum over each
`[0, s]` with `s` before the passage time is strictly below the level. This condition excludes the
paths that reach the level, or approach it from below at a jump, and only exceed it at a later time,
or never: raising such a path by an arbitrarily small positive constant makes it pass the level at a
time that stays away from the original passage time. For instance, `x t = min t 1` never exceeds the
level `1`, while `x + t / n` passes it at time `n / (n + 1)`. By the mapping theorem, convergence in
law of random paths gives convergence in law of their first-passage times when the limit almost
surely satisfies the condition. With `≥` in place of
`>` in the definition, the paths `x - 1 / n` would instead never reach a level that `x` reaches at
time `1`; the strict inequality is the one for which upper semicontinuity holds at every path.

As a function of the level, the passage time is nondecreasing and right-continuous. It is continuous
in the level at `a` exactly when the first-passage time above `a` is J1-continuous at the path. For
a random path, this holds almost surely at each level outside a countable set. So the first-passage
times of random paths which converge in law converge in law at all but countably many levels,
without any condition on the limit.

Let a random càdlàg path `Y` have independent increments, stationary or not, and almost surely start
at `0`. By a zero-one law, its first-passage time above `0` is `0` with probability `0` or `1`. The
probability is `1` if `P (0 < Y t)` does not tend to `0` as `t` decreases to `0`, for instance if
`Y t` has a symmetric law without atom at `0` for every `t > 0`. For a Poisson process it is `0`.

## Main declarations

* `TauCeti.Cadlag.firstPassage`: the first-passage time strictly above a level.
* `TauCeti.Cadlag.le_firstPassage_iff`, `TauCeti.Cadlag.firstPassage_lt_iff`,
  `TauCeti.Cadlag.firstPassage_eq_iInf`, `TauCeti.Cadlag.firstPassage_eq_top_iff`: the
  characterizing order properties.
* `TauCeti.Cadlag.firstPassage_eq_zero_iff`: the passage time is zero exactly when the path exceeds
  the level at arbitrarily small positive times.
* `TauCeti.Cadlag.firstPassage_ne_zero_of_apply_zero_lt`: a path that starts strictly below the
  level does not pass it at time `0`.
* `TauCeti.Cadlag.le_apply_firstPassage`: at a finite passage time the path is at least the level.
* `TauCeti.Cadlag.apply_firstPassage`: without an upward jump at a finite passage time, a path that
  starts at most at the level is equal to the level there.
* `TauCeti.Cadlag.runningSup_firstPassage`: at the passage time a path equals its running supremum.
* `TauCeti.Cadlag.exists_mem_Icc_runningSup_eq`: a path equals its running supremum at some time
  between any two times at which the running supremum differs.
* `TauCeti.Cadlag.firstPassage_runningSup`: a path and its running supremum have the same passage
  times.
* `TauCeti.Cadlag.monotone_firstPassage`, `TauCeti.Cadlag.isRightContinuous_firstPassage`:
  monotonicity and right continuity in the level.
* `TauCeti.Cadlag.firstPassage_le_add_firstPassage_restart`,
  `TauCeti.Cadlag.firstPassage_eq_add_firstPassage_restart`: a bound for the passage time by that of
  the path restarted at a given time, and the equality if this time is at most the passage time.
* `TauCeti.Cadlag.measurable_firstPassage`: Borel measurability on the Skorokhod space.
* `MeasureTheory.Adapted.isStoppingTime_firstPassage`: the stopping-time property, for random
  càdlàg paths.
* `ProbabilityTheory.HasIndepIncrements.measure_firstPassage_zero_eq_zero_or_one`: the zero-one law
  for immediate passage above `0`, for independent increments.
* `ProbabilityTheory.HasIndepIncrements.ae_firstPassage_zero_eq_zero_of_not_tendsto`: a sufficient
  condition for almost surely immediate passage above `0`.
* `TauCeti.Cadlag.upperSemicontinuous_hittingAfter`: upper semicontinuity of the hitting time of
  an open set, for càdlàg paths in any pseudo-extended-metric space.
* `TauCeti.Cadlag.upperSemicontinuous_firstPassage`,
  `TauCeti.Cadlag.continuousAt_firstPassage`: semicontinuity and continuity for the J1 topology.
* `TauCeti.Cadlag.continuousAt_firstPassage_iff`: the paths at which it is J1-continuous.
* `TauCeti.Cadlag.continuousAt_firstPassage_apply_zero_iff`: the first-passage time above the
  starting point of a path is J1-continuous there exactly when it is zero.
* `TauCeti.Cadlag.ae_continuousAt_firstPassage_iff`: the same for a random path which almost surely
  starts at a given level.
* `TauCeti.Cadlag.continuousAt_firstPassage_iff_eq_hittingAfter_Ici`: the paths without negative
  jumps among them are those that pass strictly above the level as soon as they reach it.
* `TauCeti.Cadlag.continuousAt_firstPassage_iff_continuousAt_level`: continuity in the path is
  equivalent to continuity in the level.
* `AEMeasurable.countable_setOf_not_ae_continuousAt_firstPassage`: for a random path, almost sure
  J1-continuity can fail at countably many levels only.
* `MeasureTheory.TendstoInDistribution.firstPassage_pi`,
  `MeasureTheory.TendstoInDistribution.firstPassage`: convergence in law of first-passage times,
  jointly above countably many levels and above one level, if the first-passage time above each of
  these levels is almost surely J1-continuous at the limit.
* `MeasureTheory.TendstoInDistribution.countable_setOf_not_tendstoInDistribution_firstPassage`:
  convergence in law of the first-passage times above all but countably many levels, for every
  limit.

## References

* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Chapter I, for the zero-one law in the case of Lévy processes.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, §12 and §16, for
  the J1 topology and the continuity of functionals of càdlàg paths at continuity times.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, §§5 and 7.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {x : Cadlag ℝ} {a b : ℝ} {t : ℝ≥0} {τ : ℝ≥0∞}

/-- The **first-passage time** of a real càdlàg path `x` strictly above the level `a`: the
infimum of the times `t` with `a < x t`, and `∞` when there are none. It is the hitting time
`Function.hittingAfter` of the open half-line `(a, ∞)` from time `0`, read in
`ℝ≥0∞ = WithTop ℝ≥0`. -/
noncomputable def firstPassage (a : ℝ) (x : Cadlag ℝ) : ℝ≥0∞ :=
  Function.hittingAfter (fun t ↦ x t) (Ioi a) 0

/-- The first-passage time is the hitting time of the open half-line above the level. -/
theorem firstPassage_def (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x = Function.hittingAfter (fun t ↦ x t) (Ioi a) 0 := (rfl)

/-! ### Order properties -/

/-- A time is at most the first-passage time exactly when it is at most every time at which the
path exceeds the level. -/
theorem le_firstPassage_iff : τ ≤ firstPassage a x ↔ ∀ t : ℝ≥0, a < x t → τ ≤ t :=
  Function.le_hittingAfter_iff.trans <| forall_congr' fun _ ↦ ⟨fun h ↦ h zero_le, fun h _ ↦ h⟩

/-- The first-passage time is before `τ` exactly when the path exceeds the level at some time
before `τ`. -/
theorem firstPassage_lt_iff : firstPassage a x < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ a < x t :=
  Function.hittingAfter_lt_iff_exists.trans <| exists_congr fun _ ↦ and_iff_right zero_le

/-- The first-passage time is the infimum of the times at which the path exceeds the level. -/
theorem firstPassage_eq_iInf (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x = ⨅ (t : ℝ≥0) (_ : a < x t), (t : ℝ≥0∞) :=
  le_antisymm (le_iInf₂ fun _ h ↦ le_firstPassage_iff.1 le_rfl _ h)
    (le_firstPassage_iff.2 fun t h ↦ iInf₂_le t h)

/-- The first-passage time is at most every time at which the path exceeds the level. -/
theorem firstPassage_le_of_lt_apply (h : a < x t) : firstPassage a x ≤ t :=
  Function.hittingAfter_le_of_mem zero_le h

/-- Before its first-passage time, a path stays at most the level. -/
theorem apply_le_of_lt_firstPassage (h : (t : ℝ≥0∞) < firstPassage a x) : x t ≤ a :=
  not_lt.1 fun hlt ↦ (firstPassage_le_of_lt_apply hlt).not_gt h

/-- The first-passage time is infinite exactly when the path never exceeds the level. -/
@[simp] theorem firstPassage_eq_top_iff : firstPassage a x = ⊤ ↔ ∀ t : ℝ≥0, x t ≤ a := by
  rw [← top_le_iff, le_firstPassage_iff]
  simp only [top_le_iff, ENNReal.coe_ne_top, imp_false, not_lt]

/-- A path that exceeds `a` exactly at the times after `t` has first-passage time `t`. -/
theorem firstPassage_eq_coe_of_forall_lt_apply_iff (h : ∀ s, a < x s ↔ t < s) :
    firstPassage a x = t :=
  Function.hittingAfter_eq_coe_of_forall_mem_iff zero_le fun s _ ↦ h s

/-- A path that starts strictly above the level passes it at time `0`. -/
theorem firstPassage_eq_zero_of_lt_apply_zero (h : a < x 0) : firstPassage a x = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using firstPassage_le_of_lt_apply h)

/-- **Immediate passage.** The first-passage time above a level is zero exactly when the path
exceeds the level at arbitrarily small times `t > 0`. The path can start below the level, at it or
above it; if it starts strictly below, both sides are false. -/
theorem firstPassage_eq_zero_iff :
    firstPassage a x = 0 ↔ ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), a < x t := by
  by_cases h0 : a < x 0
  · exact iff_of_true (firstPassage_eq_zero_of_lt_apply_zero h0)
      ((x.isCadlag.isRightContinuous 0).eventually (lt_mem_nhds h0)).frequently
  rw [(nhdsGT_basis 0).frequently_iff]
  refine ⟨fun h r hr ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, htr, hat⟩ := firstPassage_lt_iff.1 (h.trans_lt (ENNReal.coe_pos.2 hr))
    exact ⟨t, ⟨pos_iff_ne_zero.2 fun ht ↦ h0 (ht ▸ hat), ENNReal.coe_lt_coe.1 htr⟩, hat⟩
  · by_contra hne
    obtain ⟨r, hr, hrτ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hne)
    obtain ⟨t, ht, hat⟩ := h r (ENNReal.coe_pos.1 hr)
    exact (firstPassage_le_of_lt_apply hat).not_gt ((ENNReal.coe_lt_coe.2 ht.2).trans hrτ)

/-- A path that starts strictly below the level does not pass it at time `0`, by right
continuity. -/
theorem firstPassage_ne_zero_of_apply_zero_lt (h : x 0 < a) : firstPassage a x ≠ 0 := by
  rw [Ne, firstPassage_eq_zero_iff, not_frequently]
  exact ((x.isCadlag.isRightContinuous 0).eventually (gt_mem_nhds h)).mono fun _ ht ↦ ht.not_gt

/-- A constant path above the level passes it at time `0`. -/
@[simp] theorem firstPassage_const_of_lt (h : a < b) : firstPassage a (const b) = 0 :=
  firstPassage_eq_zero_of_lt_apply_zero (by simpa)

/-- A constant path at most the level never passes it. -/
@[simp] theorem firstPassage_const_of_le (h : b ≤ a) : firstPassage a (const b) = ⊤ := by
  simpa using h

/-- At a finite first-passage time the path is at least the level, by right continuity. It need
not exceed the level there: `t ↦ t` passes above `1` at time `1`, where it equals `1`. -/
theorem le_apply_firstPassage (h : firstPassage a x ≠ ⊤) :
    a ≤ x (firstPassage a x).toNNReal :=
  -- The lemma is about hitting times in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  x.isCadlag.isRightContinuous.le_apply_of_hittingAfter_Ioi_eq (ENNReal.coe_toNNReal h).symm

/-- **Continuous passage above a level.** If a path starts at most at the level `a` and does not
jump upwards at its first-passage time above `a`, then it equals `a` at that time, when it is
finite. -/
theorem apply_firstPassage
    (hx : x (firstPassage a x).toNNReal ≤ Function.leftLim x (firstPassage a x).toNNReal)
    (h0 : x 0 ≤ a) (h : firstPassage a x ≠ ⊤) : x (firstPassage a x).toNNReal = a :=
  -- The lemma is about hitting times in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  x.isCadlag.apply_eq_of_hittingAfter_Ioi_eq hx h0 (ENNReal.coe_toNNReal h).symm

/-! ### The running supremum -/

/-- Before its first-passage time, the running supremum of a path stays at most the level. -/
theorem runningSup_le_of_lt_firstPassage (h : (t : ℝ≥0∞) < firstPassage a x) :
    x.runningSup t ≤ a :=
  (x.runningSup_le_iff).2 fun _ hs ↦
    apply_le_of_lt_firstPassage ((ENNReal.coe_le_coe.2 hs).trans_lt h)

/-- The path restarted at time `s` passes above `a - x s` when the path shifted by `s` passes
above `a`. -/
private theorem firstPassage_restart_eq_hittingAfter (a : ℝ) (x : Cadlag ℝ) (s : ℝ≥0) :
    firstPassage (a - x s) (restart s x) =
      Function.hittingAfter (fun t ↦ x (t + s)) (Ioi a) 0 := by
  have hr : (fun t ↦ restart s x t) = (· - x s) ∘ fun t ↦ x (t + s) :=
    funext fun t ↦ by simp [add_comm s]
  rw [firstPassage_def, hr, Function.hittingAfter_comp, preimage_sub_const_Ioi, sub_add_cancel]

/-- **Passage after a restart.** The path `x` passes above `a` at the latest when the path restarted
at time `s` passes above `a - x s`, the distance left at time `s`. The inequality is strict if `x`
passes above `a` before time `s`. -/
theorem firstPassage_le_add_firstPassage_restart (a : ℝ) (x : Cadlag ℝ) (s : ℝ≥0) :
    firstPassage a x ≤ s + firstPassage (a - x s) (restart s x) := by
  rw [add_comm, firstPassage_restart_eq_hittingAfter]
  -- Hitting times take values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  exact (Function.hittingAfter_start_monotone _ _ zero_le).trans_eq
    (Function.hittingAfter_add (fun t ↦ x t) (Ioi a) 0 s)

/-- **Passage after a restart before the passage time.** If the path `x` does not pass above `a`
before time `s`, then its first-passage time above `a` is `s` plus that of the path restarted at
time `s` above `a - x s`, the distance left at time `s`. Both passage times may be infinite. -/
theorem firstPassage_eq_add_firstPassage_restart {s : ℝ≥0} (h : (s : ℝ≥0∞) ≤ firstPassage a x) :
    firstPassage a x = s + firstPassage (a - x s) (restart s x) := by
  rw [add_comm, firstPassage_restart_eq_hittingAfter]
  -- Hitting times take values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  exact Function.hittingAfter_eq_hittingAfter_shift_add zero_le (by rwa [zero_add])

/-- At its first-passage time above a level, every path equals its running supremum. If the passage
time is infinite, this is the equality of the two at time `0`, the junk value of
`ENNReal.toNNReal`. -/
@[simp] theorem runningSup_firstPassage (a : ℝ) (x : Cadlag ℝ) :
    x.runningSup (firstPassage a x).toNNReal = x (firstPassage a x).toNNReal := by
  rcases eq_or_ne (firstPassage a x) ⊤ with h | h
  · rw [h, ENNReal.toNNReal_top, runningSup_zero]
  refine le_antisymm (x.runningSup_le_iff.2 fun s hs ↦ ?_) (x.self_le_runningSup _)
  rcases hs.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hs' : (s : ℝ≥0∞) < firstPassage a x :=
      (ENNReal.coe_lt_coe.2 hlt).trans_eq (ENNReal.coe_toNNReal h)
    exact (apply_le_of_lt_firstPassage hs').trans (le_apply_firstPassage h)

/-- Once the running supremum of a path exceeds the level, the path has passed it. -/
theorem firstPassage_le_of_lt_runningSup (h : a < x.runningSup t) : firstPassage a x ≤ t := by
  obtain ⟨s, hs, hlt⟩ := (x.lt_runningSup_iff).1 h
  exact (firstPassage_le_of_lt_apply hlt).trans (ENNReal.coe_le_coe.2 hs)

/-- If a path is at most `a` up to time `t`, then it does not pass `a` before `t`. -/
theorem le_firstPassage_of_runningSup_le (h : x.runningSup t ≤ a) : t ≤ firstPassage a x :=
  le_firstPassage_iff.2 fun _ hs ↦ ENNReal.coe_le_coe.2 <|
    le_of_not_ge fun hst ↦ (hs.trans_le (x.le_runningSup hst)).not_ge h

/-- Between two times at which the running supremum differs, there is a time at which the path
equals its running supremum: the first passage above the smaller of the two values. -/
theorem exists_mem_Icc_runningSup_eq {s : ℝ≥0} (h : x.runningSup s < x.runningSup t) :
    ∃ r ∈ Icc s t, x.runningSup r = x r := by
  have hle : firstPassage (x.runningSup s) x ≤ t := firstPassage_le_of_lt_runningSup h
  exact ⟨(firstPassage (x.runningSup s) x).toNNReal,
    ⟨ENNReal.le_toNNReal_of_coe_le (le_firstPassage_of_runningSup_le le_rfl)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hle),
      by simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hle⟩,
    runningSup_firstPassage _ x⟩

/-- A path and its running supremum pass every level at the same time. -/
@[simp↓] theorem firstPassage_runningSup (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x.runningSup = firstPassage a x :=
  le_antisymm (le_firstPassage_iff.2 fun _ h ↦
      firstPassage_le_of_lt_apply (h.trans_le (x.self_le_runningSup _)))
    (le_firstPassage_iff.2 fun _ h ↦ firstPassage_le_of_lt_runningSup h)

/-! ### Dependence on the level -/

/-- The first-passage time is nondecreasing in the level. -/
theorem monotone_firstPassage (x : Cadlag ℝ) : Monotone fun a ↦ firstPassage a x :=
  Function.monotone_hittingAfter_Ioi x 0

/-- The first-passage time is right-continuous in the level. -/
theorem isRightContinuous_firstPassage (x : Cadlag ℝ) :
    IsRightContinuous fun a ↦ firstPassage a x :=
  Function.isRightContinuous_hittingAfter_Ioi x 0

/-! ### Measurability and the stopping-time property -/

/-- The first-passage time is jointly Borel in the level and the path. -/
theorem measurable_firstPassage₂ :
    Measurable fun p : ℝ × Cadlag ℝ ↦ firstPassage p.1 p.2 := by
  classical
  -- By right continuity, the passage time is the infimum of the times of a countable dense set at
  -- which the path exceeds the level, a countable infimum of Borel functions of both arguments.
  set d := TopologicalSpace.denseSeq ℝ≥0
  have heq (p : ℝ × Cadlag ℝ) : firstPassage p.1 p.2 =
      ⨅ k, if p.1 < p.2 (d k) then (d k : ℝ≥0∞) else ⊤ := by
    rw [firstPassage_def, p.2.isCadlag.isRightContinuous.hittingAfter_eq_iInf_of_isOpen
      isOpen_Ioi (TopologicalSpace.denseRange_denseSeq ℝ≥0)
      (fun t ht ↦ absurd ht (nhdsGT_neBot t).ne) 0]
    simp only [zero_le, true_and, mem_Ioi]
    -- The two sides differ only in reading `WithTop ℝ≥0` as `ℝ≥0∞`, which is its definition.
    rfl
  simp_rw [heq]
  exact .iInf fun k ↦ Measurable.ite
    (measurableSet_lt measurable_fst ((measurable_eval (d k)).comp measurable_snd))
    measurable_const measurable_const

/-- The first-passage time above a fixed level is a Borel function on the Skorokhod space. -/
theorem measurable_firstPassage (a : ℝ) : Measurable (firstPassage a) :=
  measurable_firstPassage₂.comp (measurable_const.prodMk measurable_id)

/-- The first-passage time of a random càdlàg path `Y` above a level is a stopping time for the
right-continuous hull `ℱ.rightCont` of every filtration `ℱ` to which `Y` is adapted, for instance
the canonical filtration when `Y` is the identity of the Skorokhod space, that is, for the
coordinate process. It need not be a stopping time for `ℱ` itself: `t ↦ t` and `t ↦ min t 1` agree
on `[0, 1]`, but only the first passes above `1` by time `1`. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_firstPassage {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y : Ω → Cadlag ℝ}
    (hY : Adapted ℱ fun t ω ↦ Y ω t) (a : ℝ) :
    IsStoppingTime ℱ.rightCont fun ω ↦ (Y ω).firstPassage a := by
  simp_rw [firstPassage_def]
  exact Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (fun t ↦ (hY t).mono (ℱ.le_rightCont t) le_rfl) (fun ω ↦ (Y ω).isCadlag.isRightContinuous)
    isOpen_Ioi 0

/-! ### Immediate passage for independent increments -/

section IndepIncrements

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}

/-- An almost everywhere measurable random càdlàg path with independent increments that almost
surely starts at `0` is almost surely equal to a measurable one with the same properties. -/
private theorem exists_measurable_ae_eq_of_hasIndepIncrements
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0) :
    ∃ Z : Ω → Cadlag ℝ, Measurable Z ∧ Y =ᵐ[P] Z ∧ HasIndepIncrements (fun t ω ↦ Z ω t) P ∧
      ∀ᵐ ω ∂P, Z ω 0 = 0 := by
  have hae := hYm.ae_eq_mk
  refine ⟨hYm.mk Y, hYm.measurable_mk, hae,
    hY.congr fun t ↦ hae.mono fun ω hω ↦ congrArg (· t) hω, ?_⟩
  filter_upwards [hae, h0] with ω hω h
  rwa [← hω]

/-- **Zero-one law for immediate passage.** Let the almost everywhere measurable random càdlàg path
`Y` have independent increments and almost surely start at `0`, for instance let it be a Lévy
process. It passes above `0` immediately, that is, it is positive at arbitrarily small times, with
probability `0` or `1`. The increments need not be stationary. -/
theorem _root_.ProbabilityTheory.HasIndepIncrements.measure_firstPassage_zero_eq_zero_or_one
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0) :
    P {ω | (Y ω).firstPassage 0 = 0} = 0 ∨ P {ω | (Y ω).firstPassage 0 = 0} = 1 := by
  have := hY.isProbabilityMeasure
  obtain ⟨Z, hZm, hae, hZ, hZ0⟩ := exists_measurable_ae_eq_of_hasIndepIncrements hY hYm h0
  have hP : P {ω | (Y ω).firstPassage 0 = 0} = P {ω | (Z ω).firstPassage 0 = 0} :=
    measure_congr (hae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω])
  rw [hP]
  have hsm (t : ℝ≥0) := (measurable_iff_eval.1 hZm t).stronglyMeasurable
  have hℱ := Filtration.stronglyAdapted_natural hsm
  have hpast : MeasurableSet[(Filtration.natural _ hsm).rightCont 0]
      {ω | (Z ω).firstPassage 0 = 0} := by
    -- A stopping time takes values in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
    simpa only [WithTop.coe_zero, ← nonpos_iff_eq_zero] using!
      hℱ.adapted.isStoppingTime_firstPassage 0 0
  refine hℱ.adapted.measure_eq_zero_or_one_of_rightCont
    (fun _ _ ↦ hZ.indep_comap_sub_natural hsm hZ0)
    (Eventually.of_forall fun ω ↦ (Z ω).isCadlag.isRightContinuous 0).exists_seq_ae_tendsto_eval
    hZ0 hpast ?_
  rw [← Filtration.iSup_natural_eq_comap _ hsm]
  exact ((Filtration.rightCont_le_of_lt _ zero_lt_one).trans (le_iSup _ 1)) _ hpast

/-- Let the almost everywhere measurable random càdlàg path `Y` have independent increments and
almost surely start at `0`, for instance let it be a Lévy process. If the probability that it is
positive at time `t` does not tend to `0` as `t` decreases to `0`, then it almost surely passes
above `0` immediately. -/
theorem _root_.ProbabilityTheory.HasIndepIncrements.ae_firstPassage_zero_eq_zero_of_not_tendsto
    (hY : HasIndepIncrements (fun t ω ↦ Y ω t) P) (hYm : AEMeasurable Y P)
    (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0)
    (h : ¬Tendsto (fun t ↦ P {ω | 0 < Y ω t}) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ ω ∂P, (Y ω).firstPassage 0 = 0 := by
  have := hY.isProbabilityMeasure
  obtain ⟨Z, hZm, hae, hZ, hZ0⟩ := exists_measurable_ae_eq_of_hasIndepIncrements hY hYm h0
  have hP (t : ℝ≥0) : P {ω | 0 < Y ω t} = P {ω | 0 < Z ω t} :=
    measure_congr (hae.mono fun ω hω ↦ by simp only [mem_ofPred_eq, hω])
  simp only [hP] at h
  have hsm (t : ℝ≥0) := (measurable_iff_eval.1 hZm t).stronglyMeasurable
  -- The probability exceeds some `δ > 0` along a sequence of times `t n > 0` tending to `0`.
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ t in 𝓝[>] 0, δ < P {ω | 0 < Z ω t} := by
    simpa [ENNReal.tendsto_nhds_zero] using h
  obtain ⟨t, ht, htδ⟩ := exists_seq_forall_of_frequently hfreq
  have hvisit := (Filtration.stronglyAdapted_natural hsm).adapted
    |>.ae_frequently_mem_of_frequently_le_measure
      (fun _ _ ↦ hZ.indep_comap_sub_natural hsm hZ0)
      (Eventually.of_forall fun ω ↦ (Z ω).isCadlag.isRightContinuous 0).exists_seq_ae_tendsto_eval
      hZ0 ht measurableSet_Ioi hδ.ne' (.of_forall fun n ↦ (htδ n).le)
  filter_upwards [hae, hvisit] with ω hω hv
  exact hω ▸ firstPassage_eq_zero_iff.2 (ht.frequently hv)

end IndepIncrements

/-! ### Continuity on the Skorokhod space -/

/-- The hitting time of an open set `U` from time `t₀` is **upper semicontinuous** on the Skorokhod
space: paths close to `x` hit `U` no later than shortly after `x` does. -/
theorem upperSemicontinuous_hittingAfter {E : Type*} [PseudoEMetricSpace E] {U : Set E}
    (hU : IsOpen U) (t₀ : ℝ≥0) :
    UpperSemicontinuous fun x : Cadlag E ↦ (Function.hittingAfter x U t₀ : ℝ≥0∞) := by
  intro x c hc
  obtain ⟨t, ht₀, htc, hxt⟩ := Function.hittingAfter_lt_iff_exists.1 hc
  -- Right continuity keeps `x` in `U` just after `t`, where `x` has a continuity time `u`;
  -- paths close to `x` are in `U` at `u` as well.
  obtain ⟨b, htb, hbc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htc
  obtain ⟨u, hu, ⟨htu, hub⟩, hxu⟩ :=
    Dense.exists_mem_Ioo_apply_mem x.dense_setOf_continuousAt (ENNReal.coe_lt_coe.1 htb)
      (x.isCadlag.isRightContinuous t) (hU.mem_nhds hxt)
  have huc : (u : ℝ≥0∞) < c := (ENNReal.coe_lt_coe.2 hub).trans hbc
  filter_upwards [(continuousAt_eval_iff.2 hu).eventually (hU.mem_nhds hxu)] with y hy
  exact (Function.hittingAfter_le_of_mem (ht₀.trans htu.le) hy).trans_lt huc

/-- The first-passage time is **upper semicontinuous** on the Skorokhod space: paths close to
`x` pass the level no later than shortly after `x` does. -/
theorem upperSemicontinuous_firstPassage (a : ℝ) : UpperSemicontinuous (firstPassage a) :=
  upperSemicontinuous_hittingAfter isOpen_Ioi 0

/-- The first-passage time above `a` is continuous on
the Skorokhod space at every path whose supremum over `[0, s]` is strictly below `a` for every
`s` before the passage time. The converse is part of `continuousAt_firstPassage_iff`. -/
theorem continuousAt_firstPassage
    (hx : ∀ s : ℝ≥0, (s : ℝ≥0∞) < firstPassage a x → x.runningSup s < a) :
    ContinuousAt (firstPassage a) x := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, upperSemicontinuous_firstPassage a x⟩
  -- Paths close to `x` stay below `a` up to a continuity time `s` of `x` between `c` and the
  -- passage time, by continuity of the running supremum at `s`.
  obtain ⟨r, hcr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hcr' : c.toNNReal < r := by
    rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ne_top_of_lt hcr)]
  obtain ⟨s, hs, hcs, hsr⟩ := x.dense_setOf_continuousAt.exists_between hcr'
  have hsτ : (s : ℝ≥0∞) < firstPassage a x := (ENNReal.coe_lt_coe.2 hsr).trans hr
  filter_upwards [(continuousAt_runningSup_apply hs).eventually (Iio_mem_nhds (hx s hsτ))]
    with y hy
  refine lt_of_lt_of_le (b := (s : ℝ≥0∞)) ?_ (le_firstPassage_of_runningSup_le (le_of_lt hy))
  rwa [← ENNReal.coe_toNNReal (ne_top_of_lt hcr), ENNReal.coe_lt_coe]

/-- **Continuity of the first-passage time.** The first-passage time above `a` is J1-continuous at a
path exactly when the supremum of the path over `[0, s]` is strictly below `a` for every `s` before
the passage. -/
theorem continuousAt_firstPassage_iff :
    ContinuousAt (firstPassage a) x ↔
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < firstPassage a x → x.runningSup s < a := by
  refine ⟨fun h s hs ↦ (runningSup_le_of_lt_firstPassage hs).lt_of_ne fun heq ↦ ?_,
    continuousAt_firstPassage⟩
  -- The paths `x + c` with `c > 0` pass `a` by time `s` and converge to `x` as `c → 0`.
  let y (c : ℝ) : Cadlag ℝ := ⟨fun t ↦ x t + c, x.isCadlag.continuous_comp (continuous_add_const c)⟩
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_of_tendstoLocallyUniformly (TendstoUniformly.tendstoLocallyUniformly ?_)
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with c hc t
    simpa [y, abs_of_pos hc.1] using hc.2
  refine hs.not_ge (le_of_tendsto (h.tendsto.comp hy) ?_)
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨u, hus, hu⟩ := x.lt_runningSup_iff.1 ((sub_lt_self a hc).trans_eq heq.symm)
  have hpass : firstPassage a (y c) ≤ u := firstPassage_le_of_lt_apply (sub_lt_iff_lt_add.1 hu)
  exact hpass.trans (ENNReal.coe_le_coe.2 hus)

/-- The first-passage time above the starting point `x 0` of a path is J1-continuous at `x` exactly
when it is zero, that is, when `x` exceeds `x 0` at arbitrarily small times
(`TauCeti.Cadlag.firstPassage_eq_zero_iff`). -/
@[simp] theorem continuousAt_firstPassage_apply_zero_iff :
    ContinuousAt (firstPassage (x 0)) x ↔ firstPassage (x 0) x = 0 := by
  rw [continuousAt_firstPassage_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  simpa using h 0 (by simpa [pos_iff_ne_zero] using hne)

/-- Let the random càdlàg path `Y` almost surely start at `a`. The first-passage time above `a` is
almost surely J1-continuous at `Y` if and only if it is almost surely zero, that is, if almost
surely `Y` exceeds `a` at arbitrarily small times. -/
theorem ae_continuousAt_firstPassage_iff {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {Y : Ω → Cadlag ℝ} (h0 : ∀ᵐ ω ∂μ, Y ω 0 = a) :
    (∀ᵐ ω ∂μ, ContinuousAt (firstPassage a) (Y ω)) ↔ ∀ᵐ ω ∂μ, (Y ω).firstPassage a = 0 :=
  eventually_congr <| h0.mono fun _ hω ↦ hω ▸ continuousAt_firstPassage_apply_zero_iff

/-- At a path without negative jumps, for instance a continuous path, the first-passage time above
`a` is J1-continuous exactly when the hitting times of `(a, ∞)` and `[a, ∞)` agree: the path exceeds
`a` at the time it first reaches `a`, or immediately after. Both times are infinite when the path
stays strictly below `a`. -/
theorem continuousAt_firstPassage_iff_eq_hittingAfter_Ici
    (hx : ∀ u : ℝ≥0, Function.leftLim x u ≤ x u) :
    ContinuousAt (firstPassage a) x ↔
      firstPassage a x = Function.hittingAfter (fun t ↦ x t) (Ici a) 0 := by
  simp only [continuousAt_firstPassage_iff, runningSup_lt_iff hx]
  have hle : (Function.hittingAfter (fun t ↦ x t) (Ici a) 0 : ℝ≥0∞) ≤ firstPassage a x :=
    Function.hittingAfter_set_antitone _ _ Ioi_subset_Ici_self
  refine ⟨fun h ↦ hle.antisymm' (Function.le_hittingAfter fun s _ hs ↦ ?_), fun h s hs u hu ↦ ?_⟩
  · exact not_lt.1 fun hlt ↦ (h s hlt s le_rfl).not_ge hs
  · exact not_le.1 (Function.notMem_of_lt_hittingAfter (A := Ici a) zero_le
      ((ENNReal.coe_le_coe.2 hu).trans_lt (hs.trans_eq h)))

/-- The first-passage time above `a` is J1-continuous at a path exactly when the first-passage time
of this path is continuous as a function of the level at `a`. -/
theorem continuousAt_firstPassage_iff_continuousAt_level :
    ContinuousAt (firstPassage a) x ↔ ContinuousAt (fun b ↦ firstPassage b x) a := by
  rw [continuousAt_firstPassage_iff]
  refine ⟨fun h ↦ continuousAt_iff_continuous_left'_right'.2
    ⟨tendsto_order.2 ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩, isRightContinuous_firstPassage x a⟩,
    fun h s hs ↦ (runningSup_le_of_lt_firstPassage hs).lt_of_ne fun heq ↦ ?_⟩
  · -- The levels between the supremum of the path up to `s` and `a` are not passed before `s`.
    obtain ⟨s, hτs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτ
    filter_upwards [Ioo_mem_nhdsLT (h s hs)] with b hb
    exact hτs.trans_le (le_firstPassage_of_runningSup_le hb.1.le)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (monotone_firstPassage x hb.le).trans_lt hτ
  · -- If the supremum up to `s` is `a`, then the levels below `a` are passed by time `s`.
    obtain ⟨b, hb, hsb⟩ := (h.eventually (lt_mem_nhds hs)).exists_lt
    exact hsb.not_ge (firstPassage_le_of_lt_runningSup (hb.trans_eq heq.symm))

/-- Let `Z` be a random càdlàg path, on a probability space or, more generally, on a space with an
s-finite measure. For all but countably many levels `a`, the first-passage time above `a` is
J1-continuous at `Z` almost everywhere. -/
theorem _root_.AEMeasurable.countable_setOf_not_ae_continuousAt_firstPassage {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SFinite μ] {Z : Ω → Cadlag ℝ}
    (hZ : AEMeasurable Z μ) :
    {a | ¬∀ᵐ ω ∂μ, ContinuousAt (firstPassage a) (Z ω)}.Countable := by
  -- Only the atoms of the running suprema at the times of a countable dense set can be exceptional.
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hsup (k : ℕ) : AEMeasurable (fun ω ↦ (Z ω).runningSup (d k)) μ :=
    ((measurable_eval (d k)).comp continuous_runningSup.measurable).comp_aemeasurable hZ
  refine (countable_iUnion fun k ↦
    Measure.countable_meas_level_set_pos₀ (hsup k).nullMeasurable).mono fun a ha ↦ ?_
  by_contra hlevel
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, pos_iff_ne_zero, not_not] at hlevel
  refine ha ?_
  filter_upwards [ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hlevel k)] with ω hω
  refine continuousAt_firstPassage fun s hs ↦ ?_
  obtain ⟨r, hsr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  obtain ⟨-, ⟨k, rfl⟩, hsk, hkr⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (ENNReal.coe_lt_coe.1 hsr)
  exact ((Z ω).monotone_runningSup hsk.le).trans_lt <|
    (runningSup_le_of_lt_firstPassage ((ENNReal.coe_lt_coe.2 hkr).trans hr)).lt_of_ne (hω k)

end TauCeti.Cadlag

namespace MeasureTheory

open TauCeti

variable {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {l : Filter ι} {X : ∀ i, Ω i → Cadlag ℝ} {Z : Ω' → Cadlag ℝ}

/-- If random càdlàg paths converge in law for the J1 topology, their first-passage times above
countably many levels `a k` converge jointly in law, provided that the first-passage time above each
`a k` is almost surely J1-continuous at the limit. By
`AEMeasurable.countable_setOf_not_ae_continuousAt_firstPassage`, all but countably many levels
qualify. -/
theorem TendstoInDistribution.firstPassage_pi {κ : Type*} [Countable κ]
    (h : TendstoInDistribution X l Z μ μ') {a : κ → ℝ}
    (hZ : ∀ k, ∀ᵐ ω ∂μ', ContinuousAt (Cadlag.firstPassage (a k)) (Z ω)) :
    TendstoInDistribution (fun i ω k ↦ (X i ω).firstPassage (a k)) l
      (fun ω k ↦ (Z ω).firstPassage (a k)) μ μ' := by
  refine h.comp_of_ae_continuousAt (g := fun x k ↦ x.firstPassage (a k))
    (fun _ ↦ (Measurable.of_eval fun k ↦ Cadlag.measurable_firstPassage (a k)).aemeasurable) ?_
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ℝ≥0∞
  simp only [continuousAt_pi]
  exact ae_all_iff.2 fun k ↦
    (ae_map_iff h.aemeasurable_limit (measurableSet_of_continuousAt _)).2 (hZ k)

/-- If random càdlàg paths converge in law for the J1 topology, their first-passage times above `a`
converge in law, provided that almost surely the limit stays strictly below `a`, in the sense of its
running supremum, at every time before its passage. -/
theorem TendstoInDistribution.firstPassage (h : TendstoInDistribution X l Z μ μ') {a : ℝ}
    (hZ : ∀ᵐ ω ∂μ', ∀ s : ℝ≥0, (s : ℝ≥0∞) < (Z ω).firstPassage a → (Z ω).runningSup s < a) :
    TendstoInDistribution (fun i ω ↦ (X i ω).firstPassage a) l (fun ω ↦ (Z ω).firstPassage a)
      μ μ' :=
  (h.firstPassage_pi (a := fun _ : Unit ↦ a) fun _ ↦
    hZ.mono fun _ ↦ Cadlag.continuousAt_firstPassage).continuous_comp (continuous_apply ())

/-- If random càdlàg paths converge in law for the J1 topology, their first-passage times above `a`
converge in law for all but countably many levels `a`. -/
theorem TendstoInDistribution.countable_setOf_not_tendstoInDistribution_firstPassage
    (h : TendstoInDistribution X l Z μ μ') :
    {a : ℝ | ¬TendstoInDistribution (fun i ω ↦ (X i ω).firstPassage a) l
      (fun ω ↦ (Z ω).firstPassage a) μ μ'}.Countable :=
  h.aemeasurable_limit.countable_setOf_not_ae_continuousAt_firstPassage.mono fun _ ↦
    mt fun ha ↦ h.firstPassage (ha.mono fun _ ↦ Cadlag.continuousAt_firstPassage_iff.1)

end MeasureTheory
