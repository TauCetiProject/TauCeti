/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Measurable
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage
import TauCeti.Topology.Order.Monotone.GeneralizedInverse

/-!
# The time at which a càdlàg path first reaches its supremum

Let `x` be a real càdlàg path on `ℝ≥0` with running supremum `S = TauCeti.Cadlag.runningSup x`.
The *supremum time* `TauCeti.Cadlag.supTime x t = inf {s | S t ≤ S s}` is the first time at which
the running supremum takes the value `S t`: it is also `inf {s | S s = S t}`
(`TauCeti.Cadlag.supTime_eq_sInf_runningSup_eq`). It is the generalized inverse of `S` at the level
`S t`, and is characterized by

`supTime x t ≤ s ↔ S t ≤ S s` (`TauCeti.Cadlag.supTime_le_iff`),

from which its order properties and its joint Borel measurability in the path and the time
(`TauCeti.Cadlag.measurable_supTime₂`) follow.

A càdlàg path need not take the value `S t` on `[0, t]`, since it can approach its supremum just
before a downward jump. So a time `s ≤ t` counts as a maximizing time when `x s = S t` or
`x (s-) = S t`, that is `max (x (s-)) (x s) = S t`, with the convention `x (0-) = x 0` of
`Function.leftLim`. The supremum time is the least maximizing time in this sense
(`TauCeti.Cadlag.isLeast_supTime`).

The times `u` with `S u = x u` are the *record times* of the path, the zeros of its drawdown
`S - x`. They need not form a closed set. The supremum time is always in their closure
(`TauCeti.Cadlag.supTime_mem_closure`), and it is the last point of this closure up to time `t` when
there is no other maximizing time (`TauCeti.Cadlag.isGreatest_supTime`).

## Main declarations

* `TauCeti.Cadlag.supTime`: the first time at which the running supremum takes its value at `t`.
* `TauCeti.Cadlag.supTime_le_iff`, `TauCeti.Cadlag.isLeast_supTime`: its characterizations.
* `TauCeti.Cadlag.supTime_mem_closure`, `TauCeti.Cadlag.isGreatest_supTime`: its relation with the
  closure of the record times.
* `TauCeti.Cadlag.measurable_supTime₂`: joint measurability in the path and the time.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI, §§1–2.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Cadlag

variable (x : Cadlag ℝ) {s t : ℝ≥0}

/-- The **supremum time** of a real càdlàg path `x` at time `t`: the first time at which its running
supremum takes the value `x.runningSup t`. It is at most `t` (`TauCeti.Cadlag.supTime_le_self`). -/
noncomputable def supTime (t : ℝ≥0) : ℝ≥0 :=
  sInf {s | x.runningSup t ≤ x.runningSup s}

/-- The defining formula of the supremum time. -/
theorem supTime_def (t : ℝ≥0) :
    x.supTime t = sInf {s | x.runningSup t ≤ x.runningSup s} := (rfl)

/-- **Characterization of the supremum time.** The supremum time at `t` is at most `s` exactly when
the running supremum at `s` is at least the running supremum at `t`. -/
theorem supTime_le_iff : x.supTime t ≤ s ↔ x.runningSup t ≤ x.runningSup s :=
  x.monotone_runningSup.csInf_setOf_le_le_iff x.runningSup.isCadlag.isRightContinuous
    ⟨t, le_rfl⟩ (OrderBot.bddBelow _)

/-- The supremum time at `t` is at most `t`. -/
theorem supTime_le_self (t : ℝ≥0) : x.supTime t ≤ t :=
  x.supTime_le_iff.2 le_rfl

/-- The running supremum at the supremum time at `t` is the running supremum at `t`: the infimum
defining the supremum time is attained. -/
@[simp] theorem runningSup_supTime (t : ℝ≥0) :
    x.runningSup (x.supTime t) = x.runningSup t :=
  le_antisymm (x.monotone_runningSup (x.supTime_le_self t)) (x.supTime_le_iff.1 le_rfl)

/-- The supremum time at `t` is the infimum of the times at which the running supremum is equal to
its value at `t`. -/
theorem supTime_eq_sInf_runningSup_eq (t : ℝ≥0) :
    x.supTime t = sInf {s | x.runningSup s = x.runningSup t} :=
  (IsLeast.csInf_eq (s := {s | x.runningSup s = x.runningSup t})
    ⟨x.runningSup_supTime t, fun _ h ↦ x.supTime_le_iff.2 h.ge⟩).symm

/-- Before the supremum time at `t`, and only then, the running supremum is below its value
at `t`. -/
theorem lt_supTime_iff : s < x.supTime t ↔ x.runningSup s < x.runningSup t := by
  simpa using x.supTime_le_iff.not

/-- The supremum time is nondecreasing in the horizon. -/
theorem monotone_supTime : Monotone x.supTime := fun _ _ h ↦
  x.supTime_le_iff.2 ((x.monotone_runningSup h).trans_eq (x.runningSup_supTime _).symm)

/-- The supremum time at `0` is `0`. -/
@[simp] theorem supTime_zero : x.supTime 0 = 0 :=
  nonpos_iff_eq_zero.1 (x.supTime_le_self 0)

/-- The supremum time at a supremum time is that time. -/
@[simp] theorem supTime_supTime (t : ℝ≥0) : x.supTime (x.supTime t) = x.supTime t :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [supTime_le_iff, runningSup_supTime]

/-- The supremum time of a constant path is `0`. -/
@[simp] theorem supTime_const (a : ℝ) (t : ℝ≥0) : (const a).supTime t = 0 :=
  nonpos_iff_eq_zero.1 ((supTime_le_iff _).2 (by simp))

/-- A path and its running supremum have the same supremum times. -/
@[simp] theorem supTime_runningSup (t : ℝ≥0) : x.runningSup.supTime t = x.supTime t := by
  simp only [supTime_def, runningSup_runningSup]

variable {x} in
/-- From the supremum time at `t` up to `t`, the running supremum is constant. -/
theorem runningSup_eq_of_supTime_le (hs : x.supTime t ≤ s) (hst : s ≤ t) :
    x.runningSup s = x.runningSup t :=
  le_antisymm (x.monotone_runningSup hst) (x.supTime_le_iff.1 hs)

/-! ### Record times -/

/-- The supremum time is in the closure of the record times. -/
theorem supTime_mem_closure (t : ℝ≥0) : x.supTime t ∈ closure {u | x.runningSup u = x u} := by
  rcases eq_zero_or_pos (x.supTime t) with h0 | h0
  · exact subset_closure (by simp [h0])
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨b, hb, hbU⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0, h0⟩
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  obtain ⟨r, hr, hSr⟩ :=
    exists_mem_Icc_runningSup_eq ((x.lt_supTime_iff.1 hc).trans_eq (x.runningSup_supTime t).symm)
  exact ⟨r, hbU ⟨hbc.trans_le hr.1, hr.2⟩, hSr⟩

/-! ### Maximizing times -/

/-- At its supremum time a path reaches its supremum, as a value or as a left limit. -/
@[simp] theorem max_leftLim_supTime (t : ℝ≥0) :
    max (leftLim x (x.supTime t)) (x (x.supTime t)) = x.runningSup t :=
  (max_leftLim_eq_runningSup_of_mem_closure (x.supTime_mem_closure t)).trans
    (x.runningSup_supTime t)

variable {x} in
/-- A maximizing time is at least the supremum time. -/
theorem supTime_le_of_max_leftLim_eq (h : max (leftLim x s) (x s) = x.runningSup t) :
    x.supTime t ≤ s :=
  x.supTime_le_iff.2 (h.ge.trans (x.max_leftLim_le_runningSup le_rfl))

/-- **The supremum time is the least maximizing time**: the first time `s ≤ t` at which the path
reaches its supremum over `[0, t]`, as a value or as a left limit. -/
theorem isLeast_supTime (t : ℝ≥0) :
    IsLeast {s | s ≤ t ∧ max (leftLim x s) (x s) = x.runningSup t} (x.supTime t) :=
  ⟨⟨x.supTime_le_self t, x.max_leftLim_supTime t⟩, fun _ h ↦ supTime_le_of_max_leftLim_eq h.2⟩

/-! ### The last record -/

variable {x} in
/-- **The supremum time as a last record.** If the path reaches its supremum over `[0, t]` only at
its supremum time, then this time is the last point up to `t` of the closure of the record times. -/
theorem isGreatest_supTime
    (h : ∀ s ≤ t, max (leftLim x s) (x s) = x.runningSup t → s = x.supTime t) :
    IsGreatest (closure {u | x.runningSup u = x u} ∩ Iic t) (x.supTime t) := by
  refine ⟨⟨x.supTime_mem_closure t, x.supTime_le_self t⟩, fun u hu ↦ not_lt.1 fun hlt ↦ ?_⟩
  exact hlt.ne' (h u hu.2 ((max_leftLim_eq_runningSup_of_mem_closure hu.1).trans
    (runningSup_eq_of_supTime_le hlt.le hu.2)))

/-! ### Measurability -/

/-- **The supremum time is jointly Borel** in the path and the time. -/
theorem measurable_supTime₂ : Measurable fun p : Cadlag ℝ × ℝ≥0 ↦ p.1.supTime p.2 := by
  refine measurable_of_Iic fun s ↦ ?_
  simp only [preimage, mem_Iic, supTime_le_iff]
  exact measurableSet_le measurable_runningSup₂
    (measurable_runningSup₂.comp (measurable_fst.prodMk measurable_const))

/-- The supremum time at a fixed time is Borel in the path. -/
theorem measurable_supTime (t : ℝ≥0) : Measurable fun x : Cadlag ℝ ↦ x.supTime t :=
  measurable_supTime₂.comp (measurable_id.prodMk measurable_const)

end TauCeti.Cadlag
