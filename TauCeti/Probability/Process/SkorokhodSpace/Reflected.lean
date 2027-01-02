/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.FirstPassage
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Path.Inf

import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Topology.Order.LeftRightLim

/-!
# First passage below a level, the running infimum and the reflected path

For a real càdlàg path `x` on `ℝ≥0`, this file provides the pathwise functionals used for a Lévy
process without negative jumps:

* `TauCeti.Cadlag.negPath` is the negated path `t ↦ -x t`, J1-continuous and Borel with underlying
  function `TauCeti.Cadlag.coe_negPath` (`TauCeti.Cadlag.continuous_negPath`,
  `TauCeti.Cadlag.measurable_negPath`).
* `TauCeti.Cadlag.firstPassageBelow a x` is the first time `x` passes strictly below the level
  `-a`, the first-passage time `TauCeti.Cadlag.firstPassage` of the negated path. At a finite
  passage time the path is at most `-a` (`TauCeti.Cadlag.apply_firstPassageBelow_le`). It is
  equal to `-a` there if it starts at least at `-a` and has no negative jump at that time
  (`TauCeti.Cadlag.apply_firstPassageBelow`), and it is then at least `-a` up to and including
  that time (`TauCeti.Cadlag.le_apply_of_le_firstPassageBelow`). The passage time is nondecreasing
  and right-continuous in `a` (`TauCeti.Cadlag.monotone_firstPassageBelow`,
  `TauCeti.Cadlag.isRightContinuous_firstPassageBelow`). If the path is equal to `-a` at the
  passage time below `-a`, then for `b ≥ 0` the passage time below `-(a + b)` is the sum of this
  time and of the first-passage time below `-b` of the path restarted at it
  (`TauCeti.Cadlag.firstPassageBelow_add`). For a restart at any earlier time see
  `TauCeti.Cadlag.firstPassageBelow_eq_add_firstPassageBelow_restart`.
* `TauCeti.Cadlag.runningInf x` is the running infimum `I t = inf_{s ≤ t} x s` of `x`, the
  negated running supremum of the negated path, again a càdlàg path: its value at `t` is
  `TauCeti.Cadlag.runningInf_apply` and equals the infimum `TauCeti.Cadlag.pathInf x 0 t` over
  `[0, t]`. The map `runningInf` is J1-continuous (`TauCeti.Cadlag.continuous_runningInf`) and
  Borel measurable (`TauCeti.Cadlag.measurable_runningInf`). As a function of time, `runningInf x`
  is continuous at `t` exactly when `x t` is at least the left limit of `runningInf x` at `t`
  (`TauCeti.Cadlag.continuousAt_runningInf_iff`), hence at every `t` when `x` has no negative jumps
  (`TauCeti.Cadlag.continuous_runningInf_of_forall_leftLim_le`).
  The value of `runningInf x` at `τ + t` is the smaller of its value at `τ` and of `x τ` plus the
  running infimum at `t` of the path restarted at `τ` (`TauCeti.Cadlag.runningInf_add`).
* `TauCeti.Cadlag.reflected x` is the path reflected at its running infimum,
  `t ↦ x t - runningInf x t`, the distance of `x` above its running minimum; it is càdlàg,
  nonnegative, vanishes at time `0` and at every first-passage time below a level
  (`TauCeti.Cadlag.reflected_firstPassageBelow`), and is Borel measurable in the path
  (`TauCeti.Cadlag.measurable_reflected`). After a zero of the reflected path, this path and
  the decrease of the running infimum are those of the restarted path
  (`TauCeti.Cadlag.reflected_add_of_reflected_eq_zero`,
  `TauCeti.Cadlag.runningInf_add_of_reflected_eq_zero`). For the negated path it is the drawdown
  `t ↦ x.runningSup t - x t` of `x` (`TauCeti.Cadlag.reflected_negPath_apply`).

The order characterizations `TauCeti.Cadlag.le_firstPassageBelow_iff`,
`TauCeti.Cadlag.firstPassageBelow_lt_iff`, `TauCeti.Cadlag.le_runningInf_iff`,
`TauCeti.Cadlag.runningInf_le` and `TauCeti.Cadlag.runningInf_lt_iff` describe these functions
through the values of the path. They are jointly Borel measurable in the path and the time or level
(`TauCeti.Cadlag.measurable_firstPassageBelow₂`, `TauCeti.Cadlag.measurable_runningInf₂`,
`TauCeti.Cadlag.measurable_reflected₂`), as well as at each fixed level or time
(`TauCeti.Cadlag.measurable_firstPassageBelow`, `TauCeti.Cadlag.measurable_runningInf_apply`,
`TauCeti.Cadlag.measurable_reflected_apply`). For a random path adapted to a filtration, the running
infimum and the reflected path are adapted (`MeasureTheory.Adapted.cadlag_runningInf`,
`MeasureTheory.Adapted.cadlag_reflected`).

The first-passage time below a level is a stopping time for the right-continuous hull
`ℱ.rightCont` of every filtration `ℱ` to which the random path is adapted
(`MeasureTheory.Adapted.isStoppingTime_firstPassageBelow`). It need not be one for `ℱ` itself.
If moreover every increment `x t - x s`, `s ≤ t`, is independent of `ℱ s`, the hull inherits these
properties of `ℱ`, so results on processes with increments independent of the past apply to the
hull and its stopping times (`MeasureTheory.Filtration.isStoppingTime_firstPassageBelow`).

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, Chapter VI, and §VII.1 (for the
  dual process `-X`).
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §8.1, pp. 231–232 (for the dual process `-X`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace TauCeti.Cadlag

section Definitions

/-- The negated path `t ↦ -x t`. -/
noncomputable def negPath (x : Cadlag ℝ) : Cadlag ℝ := map Neg.neg x

/-- The first-passage time of `x` strictly below the level `-a`: the infimum of the times `t` at
which `x t < -a`, and `∞` when there are none. It is `TauCeti.Cadlag.firstPassage a` of the
negated path `TauCeti.Cadlag.negPath x`. -/
noncomputable def firstPassageBelow (a : ℝ) (x : Cadlag ℝ) : ℝ≥0∞ :=
  firstPassage a (negPath x)

/-- The **running infimum** `I t = inf_{s ≤ t} x s` of a real càdlàg path `x`, again a càdlàg
path: the negated running supremum of the negated path. -/
noncomputable def runningInf (x : Cadlag ℝ) : Cadlag ℝ :=
  negPath (negPath x).runningSup

/-- The path `x` **reflected at its running infimum**, `t ↦ x t - runningInf x t`, the distance of
`x` above its running minimum. -/
noncomputable def reflected (x : Cadlag ℝ) : Cadlag ℝ :=
  ⟨fun t ↦ x t - runningInf x t, by
    simpa only [Pi.sub_def] using x.isCadlag.sub (runningInf x).isCadlag⟩

end Definitions

section NegPath

/-- The underlying function of the negated path is `-x`. -/
theorem coe_negPath (x : Cadlag ℝ) : ⇑(negPath x) = Neg.neg ∘ ⇑x :=
  coe_map x continuous_neg

/-- Negation is J1-continuous on the Skorokhod space. -/
@[fun_prop] theorem continuous_negPath : Continuous negPath :=
  continuous_neg.cadlagMap

/-- Negation is Borel measurable on the Skorokhod space. -/
theorem measurable_negPath : Measurable negPath :=
  continuous_negPath.measurable

/-- The negated path takes the value `-x t` at each time. -/
@[simp] theorem negPath_apply (x : Cadlag ℝ) (t : ℝ≥0) : negPath x t = -x t :=
  map_apply (f := Neg.neg) x continuous_neg t

/-- Negating a path twice gives back the path. -/
@[simp] theorem negPath_negPath (x : Cadlag ℝ) : negPath (negPath x) = x :=
  Cadlag.ext fun t ↦ by simp only [negPath_apply, neg_neg]

/-- The left limit of the negated path is the negated left limit. -/
@[simp] theorem leftLim_negPath (x : Cadlag ℝ) (t : ℝ≥0) :
    leftLim (negPath x) t = -leftLim x t := by
  rw [coe_negPath x, ← Homeomorph.coe_neg]
  exact Homeomorph.leftLim_comp (Homeomorph.neg ℝ) (⇑x) t

/-- The negated path is continuous at a time exactly when the path is. -/
@[simp] theorem continuousAt_negPath_iff {x : Cadlag ℝ} {t : ℝ≥0} :
    ContinuousAt (negPath x) t ↔ ContinuousAt x t := by
  simp only [coe_negPath, Function.comp_def, continuousAt_fun_neg_iff]

/-- Restarting the negated path is negating the restarted path. -/
@[simp] theorem restart_negPath (τ : ℝ≥0) (x : Cadlag ℝ) :
    restart τ (negPath x) = negPath (restart τ x) :=
  Cadlag.ext fun t ↦ by simp only [restart_apply, negPath_apply, neg_sub_neg, neg_sub]

end NegPath

section FirstPassageBelow

variable {x : Cadlag ℝ} {a : ℝ} {τ : ℝ≥0∞} {t : ℝ≥0}

/-- The first-passage time below `-a` is the first-passage time above `a` of the negated
path. -/
theorem firstPassageBelow_def (a : ℝ) (x : Cadlag ℝ) :
    firstPassageBelow a x = firstPassage a (negPath x) := (rfl)

/-- The first-passage time below `-a` is the hitting time of the open half-line `(-∞, -a)` from
time `0`. -/
theorem firstPassageBelow_eq_hittingAfter (a : ℝ) (x : Cadlag ℝ) :
    firstPassageBelow a x = Function.hittingAfter (fun t ↦ x t) (Iio (-a)) 0 := by
  rw [firstPassageBelow_def, firstPassage_def, coe_negPath x, Function.hittingAfter_comp,
    Set.neg_preimage, Set.neg_Ioi]

/-- A time is at most the first-passage time below `-a` exactly when it is at most every time at
which the path is strictly below `-a`. -/
theorem le_firstPassageBelow_iff :
    τ ≤ firstPassageBelow a x ↔ ∀ t : ℝ≥0, x t < -a → τ ≤ t := by
  rw [firstPassageBelow_def, le_firstPassage_iff]
  simp only [negPath_apply, lt_neg]

/-- The first-passage time below `-a` is before `τ` exactly when the path is strictly below `-a`
at some time before `τ`. -/
theorem firstPassageBelow_lt_iff :
    firstPassageBelow a x < τ ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ x t < -a := by
  rw [firstPassageBelow_def, firstPassage_lt_iff]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ by
    rw [negPath_apply, lt_neg]

/-- The first-passage time below `-a` is infinite exactly when the path stays at least `-a`. -/
@[simp] theorem firstPassageBelow_eq_top_iff :
    firstPassageBelow a x = ⊤ ↔ ∀ t : ℝ≥0, -a ≤ x t := by
  rw [firstPassageBelow_def, firstPassage_eq_top_iff]
  exact forall_congr' fun t ↦ by rw [negPath_apply, neg_le]

/-- The first-passage time below `-a` is at most every time at which the path is below `-a`. -/
theorem firstPassageBelow_le_of_apply_lt (h : x t < -a) : firstPassageBelow a x ≤ t := by
  rw [firstPassageBelow_def]
  exact firstPassage_le_of_lt_apply (x := negPath x) (by
    rw [negPath_apply, lt_neg]
    exact h)

/-- Before its first-passage time below `-a`, a path stays at least `-a`. -/
theorem le_apply_of_lt_firstPassageBelow (h : (t : ℝ≥0∞) < firstPassageBelow a x) :
    -a ≤ x t :=
  not_lt.1 fun hlt ↦ (firstPassageBelow_le_of_apply_lt hlt).not_gt h

/-- The first-passage time below `-a` is the infimum of the times at which the path is below
`-a`. -/
theorem firstPassageBelow_eq_iInf (a : ℝ) (x : Cadlag ℝ) :
    firstPassageBelow a x = ⨅ (t : ℝ≥0) (_ : x t < -a), (t : ℝ≥0∞) := by
  rw [firstPassageBelow_def, firstPassage_eq_iInf]
  simp only [negPath_apply, lt_neg]

/-- A path that is strictly below `-a` exactly at the times after `t` has first-passage time `t`
below `-a`. -/
theorem firstPassageBelow_eq_coe_of_forall_apply_lt_iff (h : ∀ s, x s < -a ↔ t < s) :
    firstPassageBelow a x = t := by
  rw [firstPassageBelow_def]
  exact firstPassage_eq_coe_of_forall_lt_apply_iff fun s ↦ by rw [negPath_apply, lt_neg, h]

/-- A path that starts strictly below `-a` passes below `-a` at time `0`. -/
theorem firstPassageBelow_eq_zero_of_apply_zero_lt (h : x 0 < -a) : firstPassageBelow a x = 0 := by
  rw [firstPassageBelow_def]
  exact firstPassage_eq_zero_of_lt_apply_zero (by rwa [negPath_apply, lt_neg])

/-- A path that starts strictly above `-a` does not pass below `-a` at time `0`. -/
theorem firstPassageBelow_ne_zero_of_lt_apply_zero (h : -a < x 0) : firstPassageBelow a x ≠ 0 := by
  rw [firstPassageBelow_def]
  exact firstPassage_ne_zero_of_apply_zero_lt (by rwa [negPath_apply, neg_lt])

/-- The path `t ↦ -c * t`, for `c > 0`, first passes below `-a` at time `max (a / c) 0`.
In particular, it passes immediately when `a ≤ 0`. -/
theorem firstPassageBelow_eq_ofReal_div_of_forall_eq_neg_mul {c : ℝ} (hc : 0 < c)
    (hx : ∀ t, x t = -c * t) : firstPassageBelow a x = ENNReal.ofReal (a / c) := by
  by_cases ha : 0 ≤ a
  · let t : ℝ≥0 := ⟨a / c, div_nonneg ha hc.le⟩
    have ht : (t : ℝ) = a / c := rfl
    have hiff (s : ℝ≥0) : x s < -a ↔ t < s := by
      rw [hx s, ← NNReal.coe_lt_coe, ht, div_lt_iff₀ hc]
      constructor <;> intro h <;> linarith
    rw [firstPassageBelow_eq_coe_of_forall_apply_lt_iff hiff]
    exact (ENNReal.ofReal_coe_nnreal (p := t)).symm
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hc.le)]
    exact firstPassageBelow_eq_zero_of_apply_zero_lt (by simp [hx, lt_of_not_ge ha])

/-- At a finite first-passage time below `-a` the path is at most `-a`, by right continuity. It
need not be strictly below `-a` there: `t ↦ -t` passes below `-1` at time `1`, where it equals
`-1`. -/
theorem apply_firstPassageBelow_le (h : firstPassageBelow a x ≠ ⊤) :
    x (firstPassageBelow a x).toNNReal ≤ -a := by
  rw [firstPassageBelow_def] at h ⊢
  simpa only [negPath_apply, le_neg] using le_apply_firstPassage h

/-- **Continuous passage below a level.** If a path starts at least at `-a` and has no negative jump
at its first-passage time below `-a`, then it equals `-a` at that time, when it is finite. -/
theorem apply_firstPassageBelow
    (hx : leftLim x (firstPassageBelow a x).toNNReal ≤ x (firstPassageBelow a x).toNNReal)
    (h0 : -a ≤ x 0) (h : firstPassageBelow a x ≠ ⊤) :
    x (firstPassageBelow a x).toNNReal = -a := by
  rw [firstPassageBelow_def] at hx h ⊢
  simpa only [negPath_apply, neg_eq_iff_eq_neg] using
    apply_firstPassage (x := negPath x) (by simpa using hx) (by simpa using neg_le.1 h0) h

/-- Up to and including its first-passage time below `-a`, a path that starts at least at `-a` stays
at least `-a`, at each time where it has no negative jump. The jump condition is needed only at the
passage time itself: before it, see `TauCeti.Cadlag.le_apply_of_lt_firstPassageBelow`. -/
theorem le_apply_of_le_firstPassageBelow (hx : leftLim x t ≤ x t) (h0 : -a ≤ x 0)
    (h : (t : ℝ≥0∞) ≤ firstPassageBelow a x) : -a ≤ x t := by
  rcases h.lt_or_eq with hlt | heq
  · exact le_apply_of_lt_firstPassageBelow hlt
  · have hpass := apply_firstPassageBelow (a := a) (x := x)
      (by rw [← heq]; simpa using hx) h0 (by rw [← heq]; exact ENNReal.coe_ne_top)
    rw [← heq] at hpass
    simpa using hpass.ge

/-- The first-passage time below `-a` is nondecreasing in `a`. -/
theorem monotone_firstPassageBelow (x : Cadlag ℝ) : Monotone fun a ↦ firstPassageBelow a x := by
  simpa only [firstPassageBelow_def] using monotone_firstPassage (negPath x)

/-- The first-passage time below `-a` is right-continuous in `a`. -/
theorem isRightContinuous_firstPassageBelow (x : Cadlag ℝ) :
    IsRightContinuous fun a ↦ firstPassageBelow a x := by
  simpa only [firstPassageBelow_def] using isRightContinuous_firstPassage (negPath x)

/-- **Passage below a level after a restart.** If the path `x` does not pass below `-a` before time
`t`, then its first-passage time below `-a` is `t` plus that of the path restarted at time `t` below
`-(a + x t)`. Both passage times may be infinite. -/
theorem firstPassageBelow_eq_add_firstPassageBelow_restart
    (h : (t : ℝ≥0∞) ≤ firstPassageBelow a x) :
    firstPassageBelow a x = t + firstPassageBelow (a + x t) (restart t x) := by
  rw [firstPassageBelow_def] at h
  rw [firstPassageBelow_def, firstPassage_eq_add_firstPassage_restart h, firstPassageBelow_def,
    restart_negPath, negPath_apply, sub_neg_eq_add]

/-- **Successive passages below two levels.** Let a path be equal to `-a` at its first-passage time
below `-a`, if this time is finite. Then for `b ≥ 0` its first-passage time below `-(a + b)` is the
one below `-a` plus that of the path restarted at the latter time below `-b`. All these times may
be infinite. -/
theorem firstPassageBelow_add {b : ℝ} (hb : 0 ≤ b)
    (hx : firstPassageBelow a x ≠ ⊤ → x (firstPassageBelow a x).toNNReal = -a) :
    firstPassageBelow (a + b) x = firstPassageBelow a x +
      firstPassageBelow b (restart (firstPassageBelow a x).toNNReal x) := by
  have hle : firstPassageBelow a x ≤ firstPassageBelow (a + b) x :=
    monotone_firstPassageBelow x (le_add_of_nonneg_right hb)
  rcases eq_or_ne (firstPassageBelow a x) ⊤ with h | h
  · rw [h, top_add, ← top_le_iff, ← h]
    exact hle
  · have heq := firstPassageBelow_eq_add_firstPassageBelow_restart
      ((ENNReal.coe_toNNReal h).trans_le hle)
    rwa [hx h, add_neg_cancel_comm, ENNReal.coe_toNNReal h] at heq

end FirstPassageBelow

section RunningInf

variable (x : Cadlag ℝ) {s t : ℝ≥0} {a : ℝ}

/-- At each time, the running infimum is minus the running supremum of the negated path. -/
theorem runningInf_apply (t : ℝ≥0) : runningInf x t = -(negPath x).runningSup t := by
  simp only [runningInf, negPath_apply]

/-- The running supremum of the negated path is the negated running infimum of the path. -/
@[simp] theorem runningSup_negPath : (negPath x).runningSup = negPath (runningInf x) := by
  rw [runningInf, negPath_negPath]

/-- The running infimum of the negated path is the negated running supremum of the path. -/
@[simp] theorem runningInf_negPath : runningInf (negPath x) = negPath x.runningSup := by
  rw [runningInf, negPath_negPath]

/-- The running infimum of a path is the infimum of the path over `[0, t]`. -/
theorem runningInf_eq_pathInf : runningInf x t = x.pathInf 0 t := by
  refine eq_of_forall_le_iff fun a ↦ ?_
  rw [runningInf_apply, le_neg, runningSup_le_iff, x.le_pathInf_iff zero_le]
  simp

/-- A level is at most the running infimum at `t` exactly when the path is at least that level up
to time `t`. -/
theorem le_runningInf_iff : a ≤ runningInf x t ↔ ∀ s ≤ t, a ≤ x s := by
  rw [runningInf_eq_pathInf, x.le_pathInf_iff zero_le]
  exact ⟨fun h s hs ↦ h s zero_le hs, fun h s _ hs ↦ h s hs⟩

/-- The running infimum at `t` is at most the value of the path at every time `s ≤ t`. -/
theorem runningInf_le (hst : s ≤ t) : runningInf x t ≤ x s := by
  rw [runningInf_eq_pathInf]
  exact x.pathInf_le zero_le hst

/-- The running infimum is strictly below a level at `t` exactly when the path is strictly below
it at some time up to `t`. -/
theorem runningInf_lt_iff : runningInf x t < a ↔ ∃ s ≤ t, x s < a := by
  rw [runningInf_eq_pathInf, x.pathInf_lt_iff (s := 0) (t := t) zero_le]
  simp only [zero_le, true_and]

/-- The running infimum is nonincreasing. -/
theorem antitone_runningInf : Antitone (runningInf x) := by
  intro s t hst
  rw [runningInf_eq_pathInf, runningInf_eq_pathInf]
  exact x.antitoneOn_pathInf_right 0 (Set.mem_Ici.2 (zero_le : (0 : ℝ≥0) ≤ s))
    (Set.mem_Ici.2 (zero_le : (0 : ℝ≥0) ≤ t)) hst

/-- The running infimum is J1-continuous in the path. -/
theorem continuous_runningInf : Continuous (runningInf : Cadlag ℝ → Cadlag ℝ) :=
  continuous_negPath.comp (continuous_runningSup.comp continuous_negPath)

/-- The running infimum is Borel measurable in the path. -/
theorem measurable_runningInf : Measurable (runningInf : Cadlag ℝ → Cadlag ℝ) :=
  continuous_runningInf.measurable

/-- The path `runningInf x`, considered in its time variable, is continuous at `t` exactly when
the left limit of `runningInf x` at `t` is at most `x t`: the running infimum is right-continuous,
and it jumps only when `x` jumps below its earlier infimum. -/
theorem continuousAt_runningInf_iff {x : Cadlag ℝ} {t : ℝ≥0} :
    ContinuousAt (runningInf x) t ↔ leftLim (runningInf x) t ≤ x t := by
  rw [← continuousAt_negPath_iff, ← runningSup_negPath, continuousAt_runningSup_iff]
  simp

/-- The path `runningInf x`, considered in its time variable, is continuous at every time at which
`x` has no negative jump. -/
theorem continuousAt_runningInf_of_leftLim_le {x : Cadlag ℝ} {t : ℝ≥0} (h : leftLim x t ≤ x t) :
    ContinuousAt (runningInf x) t := by
  rw [← continuousAt_negPath_iff, ← runningSup_negPath]
  exact continuousAt_runningSup_of_le_leftLim (by simpa using h)

/-- On a path without negative jumps, the running infimum is a continuous function of time. -/
theorem continuous_runningInf_of_forall_leftLim_le {x : Cadlag ℝ} (hx : ∀ t, leftLim x t ≤ x t) :
    Continuous (runningInf x) :=
  continuous_iff_continuousAt.2 fun t ↦ continuousAt_runningInf_of_leftLim_le (hx t)

/-- Before its first-passage time below `-a`, a path's running infimum stays at least `-a`. -/
theorem le_runningInf_of_lt_firstPassageBelow (h : (t : ℝ≥0∞) < firstPassageBelow a x) :
    -a ≤ runningInf x t := by
  rw [runningInf_apply]
  exact neg_le_neg (runningSup_le_of_lt_firstPassage (x := negPath x)
    (by rw [← firstPassageBelow_def]; exact h))

/-- At its first-passage time below a level, every path equals its running infimum. If the passage
time is infinite, this is the equality of the two at time `0`, the junk value of
`ENNReal.toNNReal`. -/
@[simp] theorem runningInf_firstPassageBelow (a : ℝ) (x : Cadlag ℝ) :
    runningInf x (firstPassageBelow a x).toNNReal = x (firstPassageBelow a x).toNNReal := by
  rw [firstPassageBelow_def, runningInf_apply, runningSup_firstPassage, negPath_apply, neg_neg]

/-- The first-passage time below `-a` is at most `t` when the running infimum falls below
`-a` by time `t`. -/
theorem firstPassageBelow_le_of_runningInf_lt (h : runningInf x t < -a) :
    firstPassageBelow a x ≤ t := by
  rw [firstPassageBelow_def]
  exact firstPassage_le_of_lt_runningSup (by rwa [runningSup_negPath, negPath_apply, lt_neg])

/-- A time is at most the first-passage time below `-a` when the running infimum at that time is
at least `-a`. -/
theorem le_firstPassageBelow_of_le_runningInf (h : -a ≤ runningInf x t) :
    (t : ℝ≥0∞) ≤ firstPassageBelow a x := by
  rw [firstPassageBelow_def]
  exact le_firstPassage_of_runningSup_le (by rwa [runningSup_negPath, negPath_apply, neg_le])

/-- A path and its running infimum have the same first-passage times below each level. -/
@[simp] theorem firstPassageBelow_runningInf (a : ℝ) (x : Cadlag ℝ) :
    firstPassageBelow a (runningInf x) = firstPassageBelow a x := by
  rw [firstPassageBelow_def, firstPassageBelow_def, ← runningSup_negPath, firstPassage_runningSup]

/-- The running infimum starts at the initial value of the path. -/
@[simp] theorem runningInf_zero : runningInf x 0 = x 0 := by
  rw [runningInf_eq_pathInf]
  exact x.pathInf_self 0

/-- The running infimum of a constant path is the same constant path. -/
@[simp] theorem runningInf_const {a : ℝ} : runningInf (const a) = const a := by
  simp [runningInf, negPath]

/-- Adding a constant to a path adds it to the running infimum. -/
theorem runningInf_map_const_add (z : ℝ) (t : ℝ≥0) :
    runningInf (map (z + ·) x) t = z + runningInf x t :=
  eq_of_forall_le_iff fun a ↦ by
    simp only [le_runningInf_iff, map_apply x (continuous_const_add z), ← sub_le_iff_le_add']

/-- The running infimum of the path restarted at `τ` is the infimum of the path over `[τ, τ + t]`,
seen from its value at `τ`. -/
theorem runningInf_restart (τ t : ℝ≥0) :
    runningInf (restart τ x) t = x.pathInf τ (τ + t) - x τ := by
  rw [runningInf_eq_pathInf, x.pathInf_restart τ zero_le, add_zero]

/-- The running infimum at `τ + t` is the smaller of the running infimum at `τ` and of the infimum
over `[τ, τ + t]`, which is `x τ` plus the running infimum at `t` of the restarted path. -/
theorem runningInf_add (τ t : ℝ≥0) :
    runningInf x (τ + t) = min (runningInf x τ) (x τ + runningInf (restart τ x) t) := by
  rw [runningInf_restart, add_sub_cancel, runningInf_eq_pathInf, runningInf_eq_pathInf,
    x.min_pathInf_eq_pathInf zero_le le_self_add]

/-- The reflected path at time `t` is the value of the path minus its running infimum. -/
theorem reflected_apply (t : ℝ≥0) : reflected x t = x t - runningInf x t := (rfl)

/-- The negated path reflected at its running infimum is the drawdown of the path: its value at `t`
is the running supremum of the path minus its current value. -/
@[simp] theorem reflected_negPath_apply (t : ℝ≥0) :
    reflected (negPath x) t = x.runningSup t - x t := by
  rw [reflected_apply, runningInf_negPath, negPath_apply, negPath_apply, neg_sub_neg]

/-- The reflected path of a constant path is the zero path. -/
@[simp] theorem reflected_const {a : ℝ} : reflected (const a) = const 0 :=
  Cadlag.ext fun t ↦ by simp [reflected_apply]

/-- The reflected path is nonnegative. -/
theorem reflected_nonneg (t : ℝ≥0) : 0 ≤ reflected x t := by
  rw [reflected_apply]
  exact sub_nonneg.2 (x.runningInf_le le_rfl)

/-- The reflected path is Borel measurable in the path. -/
theorem measurable_reflected : Measurable (reflected : Cadlag ℝ → Cadlag ℝ) :=
  measurable_iff_eval.2 fun t ↦ by
    convert (measurable_eval t).sub ((measurable_eval t).comp measurable_runningInf) using 1
    ext x
    rw [reflected_apply, Pi.sub_apply, Function.comp_apply]

/-- The reflected path vanishes at time `0`. -/
@[simp] theorem reflected_zero : reflected x 0 = 0 := by
  rw [reflected_apply, runningInf_zero, sub_self]

/-- The reflected path vanishes at the first-passage time of the path below a level: there the path
equals its running infimum. -/
@[simp] theorem reflected_firstPassageBelow (a : ℝ) (x : Cadlag ℝ) :
    reflected x (firstPassageBelow a x).toNNReal = 0 := by
  rw [reflected_apply, runningInf_firstPassageBelow, sub_self]

/-- The first-passage time below `-a` is the infimum of the times at which minus the running infimum
exceeds `a`: the function `a ↦ firstPassageBelow a x` is the right-continuous inverse of
`-runningInf x`. -/
theorem firstPassageBelow_eq_iInf_runningInf (a : ℝ) (x : Cadlag ℝ) :
    firstPassageBelow a x = ⨅ (t : ℝ≥0) (_ : a < -runningInf x t), (t : ℝ≥0∞) := by
  rw [← firstPassageBelow_runningInf, firstPassageBelow_eq_iInf]
  simp only [lt_neg]

/-- After a time `τ` at which the path equals its running infimum, the running infimum decreases as
that of the restarted path. -/
theorem runningInf_add_of_reflected_eq_zero {x : Cadlag ℝ} {τ : ℝ≥0} (h : reflected x τ = 0)
    (t : ℝ≥0) : runningInf x (τ + t) = runningInf x τ + runningInf (restart τ x) t := by
  have h0 : runningInf (restart τ x) t ≤ 0 := by
    simpa using (restart τ x).runningInf_le (zero_le (a := t))
  have heq : x τ = runningInf x τ := by simpa only [reflected_apply, sub_eq_zero] using h
  rw [runningInf_add, heq]
  exact min_eq_right (add_le_of_nonpos_right h0)

/-- After a time `τ` at which the path equals its running infimum, the reflected path is that of the
restarted path. -/
theorem reflected_add_of_reflected_eq_zero {x : Cadlag ℝ} {τ : ℝ≥0} (h : reflected x τ = 0)
    (t : ℝ≥0) : reflected x (τ + t) = reflected (restart τ x) t := by
  have heq : x τ = runningInf x τ := by simpa only [reflected_apply, sub_eq_zero] using h
  rw [reflected_apply, reflected_apply, runningInf_add_of_reflected_eq_zero h, restart_apply, heq]
  ring

end RunningInf

section Measurability

/-- The first-passage time below a level is jointly Borel in the level and the path. -/
theorem measurable_firstPassageBelow₂ :
    Measurable fun p : ℝ × Cadlag ℝ ↦ firstPassageBelow p.1 p.2 := by
  have hpair : Measurable fun p : ℝ × Cadlag ℝ ↦ (p.1, negPath p.2) :=
    measurable_fst.prodMk (measurable_negPath.comp measurable_snd)
  simpa only [Function.comp_def, firstPassageBelow_def] using
    measurable_firstPassage₂.comp hpair

/-- The running infimum is jointly Borel in the path and the time. -/
theorem measurable_runningInf₂ :
    Measurable fun p : Cadlag ℝ × ℝ≥0 ↦ runningInf p.1 p.2 :=
  measurable_eval₂.comp ((measurable_runningInf.comp measurable_fst).prodMk measurable_snd)

/-- The reflected path is jointly Borel in the path and the time. -/
theorem measurable_reflected₂ :
    Measurable fun p : Cadlag ℝ × ℝ≥0 ↦ reflected p.1 p.2 :=
  measurable_eval₂.comp ((measurable_reflected.comp measurable_fst).prodMk measurable_snd)

/-- The first-passage time below a fixed level is Borel measurable on the Skorokhod space. -/
theorem measurable_firstPassageBelow (a : ℝ) : Measurable (firstPassageBelow a) :=
  measurable_firstPassageBelow₂.comp (measurable_const.prodMk measurable_id)

/-- The running infimum at a fixed time is Borel measurable on the Skorokhod space. -/
theorem measurable_runningInf_apply (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ runningInf x t :=
  (measurable_eval t).comp measurable_runningInf

/-- The reflected path at a fixed time is Borel measurable on the Skorokhod space. -/
theorem measurable_reflected_apply (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ reflected x t :=
  (measurable_eval t).comp measurable_reflected

end Measurability

section Adapted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y : Ω → Cadlag ℝ}

/-- The running infimum of an adapted random càdlàg path is adapted: its value at time `t` depends
only on the path up to time `t`. -/
theorem _root_.MeasureTheory.Adapted.cadlag_runningInf (hY : Adapted ℱ fun t ω ↦ Y ω t) :
    Adapted ℱ fun t ω ↦ runningInf (Y ω) t := fun t ↦ by
  simpa only [Function.comp_def, runningInf_eq_pathInf, pathInf_stop] using
    (measurable_runningInf_apply t).comp (hY.measurable_cadlag_stop t)

/-- The reflected path of an adapted random càdlàg path is adapted. -/
theorem _root_.MeasureTheory.Adapted.cadlag_reflected (hY : Adapted ℱ fun t ω ↦ Y ω t) :
    Adapted ℱ fun t ω ↦ reflected (Y ω) t :=
  hY.sub hY.cadlag_runningInf

end Adapted

section StoppingTime

/-- The first-passage time of a random càdlàg path `Y` below `-a` is a stopping time for the
right-continuous hull `ℱ.rightCont` of every filtration `ℱ` to which `Y` is adapted, for instance
when `Y` is the identity of the Skorokhod space, that is, for the coordinate process. It need not be
a stopping time for `ℱ` itself: `t ↦ -t` and `t ↦ -min t 1` agree on `[0, 1]`, but their
first-passage times below `-1` are `1` and `∞`. -/
theorem _root_.MeasureTheory.Adapted.isStoppingTime_firstPassageBelow {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y : Ω → Cadlag ℝ}
    (hY : Adapted ℱ fun t ω ↦ Y ω t) (a : ℝ) :
    IsStoppingTime ℱ.rightCont fun ω ↦ firstPassageBelow a (Y ω) := by
  simp_rw [firstPassageBelow_eq_hittingAfter]
  exact Adapted.isStoppingTime_hittingAfter_of_isOpen_of_isRightContinuous
    (fun t ↦ (hY t).mono (ℱ.le_rightCont t) le_rfl) (fun ω ↦ (Y ω).isCadlag.isRightContinuous)
    isOpen_Iio 0

/-- **First passage below a level and the right-continuous hull.** Let the coordinate process be
adapted to a filtration `ℱ`, and let every increment `x t - x s`, `s ≤ t`, be independent of `ℱ s`
under a probability measure `Q`. Then both properties hold for the right-continuous hull
`ℱ.rightCont`, and for every real `a` the first-passage time below `-a` is a stopping time for
`ℱ.rightCont`. The zero measure is allowed as well. -/
theorem _root_.MeasureTheory.Filtration.isStoppingTime_firstPassageBelow
    {Q : Measure (Cadlag ℝ)} [IsZeroOrProbabilityMeasure Q]
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cadlag ℝ)))
    (hℱ : StronglyAdapted ℱ fun t (x : Cadlag ℝ) ↦ x t)
    (hind : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance) (ℱ s) Q) :
    StronglyAdapted ℱ.rightCont (fun t (x : Cadlag ℝ) ↦ x t) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (.comap (fun x : Cadlag ℝ ↦ x t - x s) inferInstance) (ℱ.rightCont s) Q) ∧
      ∀ a : ℝ, IsStoppingTime ℱ.rightCont (firstPassageBelow a) := by
  refine ⟨fun t ↦ (hℱ t).mono (ℱ.le_rightCont t), fun s t hst ↦ ?_,
    hℱ.adapted.isStoppingTime_firstPassageBelow⟩
  -- The increment over `[s, t]` is one coordinate of the process of all increments after `s`.
  exact indep_of_indep_of_le_left
    (hℱ.adapted.indep_comap_sub_Ici_rightCont hind
      (ae_of_all _ fun x ↦ x.isCadlag.isRightContinuous s))
    (MeasurableSpace.comap_le_comap_pi (g := fun (u : Ici s) (x : Cadlag ℝ) ↦ x u - x s) ⟨t, hst⟩)

end StoppingTime

end TauCeti.Cadlag
