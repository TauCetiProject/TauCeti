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
import TauCeti.Topology.Order.LeftRightLim

/-!
# The time at which a càdlàg path first reaches its supremum

Let `x` be a real càdlàg path on `ℝ≥0` with running supremum `S = TauCeti.Cadlag.runningSup x`.
The *supremum time* `TauCeti.Cadlag.supTime x t = inf {s | S s = S t}` is the first time at which
the running supremum takes the value `S t`. It is characterized by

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

variable (x : Cadlag ℝ) {r s t : ℝ≥0}

/-- The **supremum time** of a real càdlàg path `x` at time `t`: the first time at which its running
supremum takes the value `x.runningSup t`. It is at most `t` (`TauCeti.Cadlag.supTime_le_self`). -/
noncomputable def supTime (t : ℝ≥0) : ℝ≥0 :=
  sInf {s | x.runningSup s = x.runningSup t}

/-- The defining formula of the supremum time. -/
theorem supTime_def (t : ℝ≥0) :
    x.supTime t = sInf {s | x.runningSup s = x.runningSup t} := (rfl)

/-- The supremum time at `t` is at most `t`. -/
theorem supTime_le_self (t : ℝ≥0) : x.supTime t ≤ t :=
  csInf_le (OrderBot.bddBelow _) rfl

/-- The running supremum at the supremum time at `t` is the running supremum at `t`: by
right-continuity, the infimum defining the supremum time is attained. -/
@[simp] theorem runningSup_supTime (t : ℝ≥0) :
    x.runningSup (x.supTime t) = x.runningSup t := by
  refine le_antisymm (x.monotone_runningSup (x.supTime_le_self t)) (not_lt.1 fun hlt ↦ ?_)
  -- Otherwise `S` stays below `S t` on a right neighbourhood of the infimum.
  have hev : ∀ᶠ u in 𝓝[>] x.supTime t, x.runningSup u < x.runningSup t :=
    (x.runningSup.isCadlag.isRightContinuous _).eventually (Iio_mem_nhds hlt)
  obtain ⟨b, hb, hbsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨u, hu, hub⟩ := exists_lt_of_csInf_lt (s := {s | x.runningSup s = x.runningSup t})
    ⟨t, rfl⟩ hb
  rcases (csInf_le (OrderBot.bddBelow _) hu : x.supTime t ≤ u).lt_or_eq with h | h
  · exact (hbsub ⟨h, hub⟩).ne hu
  · exact hlt.ne ((congrArg x.runningSup h).trans hu)

/-- **Characterization of the supremum time.** The supremum time at `t` is at most `s` exactly when
the running supremum at `s` is at least the running supremum at `t`. -/
theorem supTime_le_iff : x.supTime t ≤ s ↔ x.runningSup t ≤ x.runningSup s := by
  refine ⟨fun h ↦ (x.runningSup_supTime t).ge.trans (x.monotone_runningSup h), fun h ↦ ?_⟩
  rcases le_total s t with hst | hts
  · exact csInf_le (OrderBot.bddBelow _) (le_antisymm (x.monotone_runningSup hst) h)
  · exact (x.supTime_le_self t).trans hts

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

/-! ### Maximizing times -/

/-- The value and the left limit of a path at a time `s ≤ t` are at most its running supremum
at `t`. -/
theorem max_leftLim_le_runningSup (hst : s ≤ t) : max (leftLim x s) (x s) ≤ x.runningSup t :=
  max_le (leftLim_le_of_forall_le fun _ hu ↦ x.le_runningSup (hu.trans hst)) (x.le_runningSup hst)

variable {x} in
/-- A time `s ≤ t` is a maximizing time exactly when the left limit or the value of the path at `s`
is its running supremum at `t`. -/
theorem max_leftLim_eq_runningSup_iff (hst : s ≤ t) :
    max (leftLim x s) (x s) = x.runningSup t ↔
      leftLim x s = x.runningSup t ∨ x s = x.runningSup t := by
  have h := max_le_iff.1 (x.max_leftLim_le_runningSup hst)
  grind

/-- At its supremum time a path reaches its supremum, as a value or as a left limit. -/
theorem max_leftLim_supTime (t : ℝ≥0) :
    max (leftLim x (x.supTime t)) (x (x.supTime t)) = x.runningSup t := by
  set g := x.supTime t with hg
  refine le_antisymm (x.max_leftLim_le_runningSup (x.supTime_le_self t)) (not_lt.1 fun hlt ↦ ?_)
  have hxg := (le_max_right _ _).trans_lt hlt
  rcases eq_zero_or_pos g with h0 | h0
  · rw [← x.runningSup_supTime, ← hg, h0, runningSup_zero] at hxg
    exact hxg.false
  -- Just before `g` the path stays below some `c < S t`. So `S` is at most `max (S b) c` at every
  -- time from some `b < g` up to `g`, and this is less than `S t`.
  obtain ⟨c, hc, hct⟩ := exists_between hlt
  obtain ⟨b, hb, hbsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1
    ((x.isCadlag.tendsto_nhdsLT_leftLim g).eventually
      (Iio_mem_nhds ((le_max_left _ _).trans_lt hc)))
  have hSb : x.runningSup b < x.runningSup t := x.lt_supTime_iff.1 hb
  refine (max_lt hSb hct).not_ge ((x.runningSup_supTime t).ge.trans
    (x.runningSup_le_iff.2 fun u hu ↦ ?_))
  rcases le_or_gt u b with hub | hbu
  · exact (x.le_runningSup hub).trans (le_max_left _ _)
  rcases hu.lt_or_eq with hug | rfl
  · exact (hbsub ⟨hbu, hug⟩ : x u < c).le.trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans hc.le).trans (le_max_right _ _)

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

/-! ### Record times -/

variable {x} in
/-- Between two times at which the running supremum differs, there is a time at which the path
equals its running supremum. -/
theorem exists_mem_Icc_runningSup_eq (h : x.runningSup s < x.runningSup t) :
    ∃ r ∈ Icc s t, x.runningSup r = x r := by
  -- Take the first passage above the level `S s`.
  have hle : firstPassage (x.runningSup s) x ≤ t := firstPassage_le_of_lt_runningSup h
  have hge : s ≤ firstPassage (x.runningSup s) x := le_firstPassage_of_runningSup_le le_rfl
  have hne : firstPassage (x.runningSup s) x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hlevel := le_apply_firstPassage hne
  lift firstPassage (x.runningSup s) x to ℝ≥0 using hne with r hr
  rw [ENNReal.toNNReal_coe] at hlevel
  refine ⟨r, ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩,
    le_antisymm (x.runningSup_le_iff.2 fun u hu ↦ ?_) (x.self_le_runningSup r)⟩
  rcases hu.lt_or_eq with hur | rfl
  · exact (apply_le_of_lt_firstPassage (hr ▸ ENNReal.coe_lt_coe.2 hur)).trans hlevel
  · exact le_rfl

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

variable {x} in
/-- At a time in the closure of the record times, the path reaches its running supremum, as a value
or as a left limit. The converse fails at `t = 1` for the path equal to `u ↦ -u (1 - u)` on `[0, 1)`
and to `-1` from `1` on, whose only record time is `0`. -/
theorem max_leftLim_eq_runningSup_of_mem_closure
    (h : t ∈ closure {u | x.runningSup u = x u}) :
    max (leftLim x t) (x t) = x.runningSup t := by
  rw [mem_closure_iff_frequently, ← nhdsLT_sup_nhdsGE t, frequently_sup] at h
  rcases h with h | h
  · -- Record times accumulate from the left: the left limits of `x` and `S` agree.
    have hlim := (x.runningSup.isCadlag.tendsto_nhdsLT_leftLim t).sub
      (x.isCadlag.tendsto_nhdsLT_leftLim t)
    have h0 : leftLim x.runningSup t - leftLim x t = 0 :=
      isClosed_singleton.mem_of_frequently_of_tendsto
        (h.mono fun u hu ↦ sub_eq_zero.2 hu) hlim
    rw [x.runningSup_eq_max_leftLim, sub_eq_zero.1 h0]
  · -- Record times accumulate from the right: `t` is a record time.
    have hlim := (isRightContinuous_iff_continuousWithinAt_Ici.1
      (x.runningSup.isCadlag.isRightContinuous.sub x.isCadlag.isRightContinuous) t).tendsto
    have h0 : x.runningSup t - x t = 0 :=
      isClosed_singleton.mem_of_frequently_of_tendsto
        (h.mono fun u hu ↦ sub_eq_zero.2 hu) hlim
    exact le_antisymm (x.max_leftLim_le_runningSup le_rfl)
      ((sub_eq_zero.1 h0).le.trans (le_max_right _ _))

variable {x} in
/-- **The supremum time as a last record.** If the path reaches its supremum over `[0, t]` only at
its supremum time, then this time is the last point up to `t` of the closure of the record times. -/
theorem isGreatest_supTime
    (h : ∀ s ≤ t, max (leftLim x s) (x s) = x.runningSup t → s = x.supTime t) :
    IsGreatest (closure {u | x.runningSup u = x u} ∩ Iic t) (x.supTime t) := by
  refine ⟨⟨x.supTime_mem_closure t, x.supTime_le_self t⟩, fun u hu ↦ not_lt.1 fun hlt ↦ ?_⟩
  have hSu : x.runningSup u = x.runningSup t :=
    le_antisymm (x.monotone_runningSup hu.2) (x.supTime_le_iff.1 hlt.le)
  exact hlt.ne' (h u hu.2 ((max_leftLim_eq_runningSup_of_mem_closure hu.1).trans hSu))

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
