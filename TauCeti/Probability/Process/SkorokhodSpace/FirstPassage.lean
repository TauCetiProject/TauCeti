/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Probability.Process.SkorokhodSpace.Filtration
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup

import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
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
passage time the path is at least the level, by right continuity, but it need not exceed it.

The passage time is a Borel function on the Skorokhod space, and a stopping time for the
right-continuous hull of every filtration to which the coordinate process is adapted. As a
functional on the Skorokhod space with its J1 topology, it is upper semicontinuous at every path,
and continuous at every path whose supremum over each `[0, s]` with `s` before the passage time is
strictly below the level. Without that hypothesis continuity can fail: `x t = min t 1` never
exceeds the level `1`, while `x + t / n` passes it at time `n / (n + 1)`. With `≥` in place of
`>` in the definition, the paths `x - 1 / n` would instead never reach a level that `x` reaches at
time `1`; the strict inequality is the one for which upper semicontinuity holds at every path.

As a function of the level, the passage time is nondecreasing and right-continuous.

## Main declarations

* `TauCeti.Cadlag.firstPassage`: the first-passage time strictly above a level.
* `TauCeti.Cadlag.le_firstPassage_iff`, `TauCeti.Cadlag.firstPassage_lt_iff`,
  `TauCeti.Cadlag.firstPassage_eq_iInf`, `TauCeti.Cadlag.firstPassage_eq_top_iff`: the
  characterizing order properties.
* `TauCeti.Cadlag.le_apply_firstPassage`: at a finite passage time the path is at least the level.
* `TauCeti.Cadlag.firstPassage_runningSup`: a path and its running supremum have the same passage
  times.
* `TauCeti.Cadlag.monotone_firstPassage`, `TauCeti.Cadlag.isRightContinuous_firstPassage`:
  monotonicity and right continuity in the level.
* `TauCeti.Cadlag.measurable_firstPassage`: Borel measurability on the Skorokhod space.
* `TauCeti.Cadlag.isStoppingTime_firstPassage`: the stopping-time property.
* `TauCeti.Cadlag.upperSemicontinuous_firstPassage`,
  `TauCeti.Cadlag.continuousAt_firstPassage`: semicontinuity and continuity for the J1 topology.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, §12 and §16, for
  the J1 topology and the continuity of functionals of càdlàg paths at continuity times.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, §§5 and 7.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {x : Cadlag ℝ} {a : ℝ} {t : ℝ≥0} {τ : ℝ≥0∞}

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
theorem firstPassage_lt_iff : firstPassage a x < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ a < x t := by
  simp only [lt_iff_not_ge, le_firstPassage_iff, not_forall, exists_prop]
  exact exists_congr fun _ ↦ and_comm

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
theorem firstPassage_eq_top_iff : firstPassage a x = ⊤ ↔ ∀ t : ℝ≥0, x t ≤ a := by
  rw [← top_le_iff, le_firstPassage_iff]
  simp only [top_le_iff, ENNReal.coe_ne_top, imp_false, not_lt]

/-- A path that starts strictly above the level passes it at time `0`. -/
theorem firstPassage_eq_zero_of_lt_apply_zero (h : a < x 0) : firstPassage a x = 0 :=
  nonpos_iff_eq_zero.1 (by simpa using firstPassage_le_of_lt_apply h)

/-- At a finite first-passage time the path is at least the level, by right continuity. It need
not exceed the level there: `t ↦ t` passes above `1` at time `1`, where it equals `1`. -/
theorem le_apply_firstPassage (h : firstPassage a x ≠ ⊤) :
    a ≤ x (firstPassage a x).toNNReal := by
  obtain ⟨u, hu, -, hmem⟩ := x.isCadlag.isRightContinuous.exists_hittingAfter_eq_and_mem_closure h
  rw [closure_Ioi] at hmem
  -- `hu` is stated in `WithTop ℝ≥0`, which is `ℝ≥0∞` by definition.
  have hu' : firstPassage a x = u := hu
  simpa only [hu', ENNReal.toNNReal_coe, mem_Ici] using hmem

/-! ### The running supremum -/

/-- Before its first-passage time, the running supremum of a path stays at most the level. -/
theorem runningSup_le_of_lt_firstPassage (h : (t : ℝ≥0∞) < firstPassage a x) :
    x.runningSup t ≤ a :=
  (x.runningSup_le_iff).2 fun _ hs ↦
    apply_le_of_lt_firstPassage ((ENNReal.coe_le_coe.2 hs).trans_lt h)

/-- Once the running supremum of a path exceeds the level, the path has passed it. -/
theorem firstPassage_le_of_lt_runningSup (h : a < x.runningSup t) : firstPassage a x ≤ t := by
  obtain ⟨s, hs, hlt⟩ := (x.lt_runningSup_iff).1 h
  exact (firstPassage_le_of_lt_apply hlt).trans (ENNReal.coe_le_coe.2 hs)

/-- A path and its running supremum pass every level at the same time. -/
@[simp] theorem firstPassage_runningSup (a : ℝ) (x : Cadlag ℝ) :
    firstPassage a x.runningSup = firstPassage a x :=
  le_antisymm (le_firstPassage_iff.2 fun _ h ↦
      firstPassage_le_of_lt_apply (h.trans_le (x.self_le_runningSup _)))
    (le_firstPassage_iff.2 fun _ h ↦ firstPassage_le_of_lt_runningSup h)

/-! ### Dependence on the level -/

/-- The first-passage time is nondecreasing in the level. -/
theorem monotone_firstPassage (x : Cadlag ℝ) : Monotone fun a ↦ firstPassage a x :=
  fun _ _ hab ↦ Function.hittingAfter_set_antitone _ _ (Ioi_subset_Ioi hab)

/-- The first-passage time is right-continuous in the level. -/
theorem isRightContinuous_firstPassage (x : Cadlag ℝ) :
    IsRightContinuous fun a ↦ firstPassage a x := by
  intro a
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact hc.trans_le (monotone_firstPassage x (le_of_lt hb))
  · -- A time at which the path exceeds `a` is one at which it exceeds every level close enough
    -- above `a`.
    obtain ⟨t, htc, hat⟩ := firstPassage_lt_iff.1 hc
    filter_upwards [Ioo_mem_nhdsGT hat] with b hb
    exact (firstPassage_le_of_lt_apply hb.2).trans_lt htc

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

/-- The first-passage time is a stopping time for the right-continuous hull `ℱ.rightCont` of
every filtration `ℱ` to which the coordinate process is adapted, for instance the canonical
filtration. It need not be a stopping time for `ℱ` itself: `t ↦ t` and `t ↦ min t 1` agree on
`[0, 1]`, but only the first passes above `1` by time `1`. -/
theorem isStoppingTime_firstPassage
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ))}
    (hℱ : Adapted ℱ fun t (w : Cadlag ℝ) ↦ w t) (a : ℝ) :
    IsStoppingTime ℱ.rightCont (firstPassage a) := by
  simp_rw [funext (firstPassage_def a)]
  exact Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (fun t ↦ (hℱ t).mono (ℱ.le_rightCont t) le_rfl) (fun w ↦ w.isCadlag.isRightContinuous)
    isOpen_Ioi 0

/-! ### Continuity on the Skorokhod space -/

/-- The first-passage time is **upper semicontinuous** on the Skorokhod space: paths close to
`x` pass the level no later than shortly after `x` does. -/
theorem upperSemicontinuous_firstPassage (a : ℝ) : UpperSemicontinuous (firstPassage a) := by
  intro x c hc
  obtain ⟨t, htc, hat⟩ := firstPassage_lt_iff.1 hc
  -- Right continuity keeps `x` above `a` just after `t`, where `x` has a continuity time `u`;
  -- paths close to `x` are above `a` at `u` as well.
  obtain ⟨b, htb, hbc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htc
  obtain ⟨u, hu, ⟨-, hub⟩, hau⟩ :=
    Dense.exists_mem_Ioo_apply_mem x.dense_setOf_continuousAt (ENNReal.coe_lt_coe.1 htb)
      (x.isCadlag.isRightContinuous t) (Ioi_mem_nhds hat)
  have huc : (u : ℝ≥0∞) < c := (ENNReal.coe_lt_coe.2 hub).trans hbc
  filter_upwards [(continuousAt_eval_iff.2 hu).eventually (Ioi_mem_nhds hau)] with y hy
  exact (firstPassage_le_of_lt_apply hy).trans_lt huc

/-- **Continuity of the first-passage time.** The first-passage time above `a` is continuous on
the Skorokhod space at every path whose supremum over `[0, s]` is strictly below `a` for every
`s` before the passage time. -/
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
  refine lt_of_lt_of_le (b := (s : ℝ≥0∞)) ?_ (le_firstPassage_iff.2 fun t hat ↦ ?_)
  · rwa [← ENNReal.coe_toNNReal (ne_top_of_lt hcr), ENNReal.coe_lt_coe]
  · refine ENNReal.coe_le_coe.2 (le_of_not_ge fun hts ↦ ?_)
    exact (hat.trans_le (y.le_runningSup hts)).not_gt hy

end TauCeti.Cadlag
