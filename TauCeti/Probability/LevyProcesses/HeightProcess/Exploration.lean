/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Path.Inf

import TauCeti.Topology.Order.LeftRightLim

/-!
# The exploration measure of a real càdlàg path

Let `x` be a real càdlàg path and `t` a time. A time `s ∈ (0, t]` is an *ancestral time* of `t`
(`TauCeti.Cadlag.ancestorSet`) when the left limit `x (s-)` lies strictly below the future
infimum `inf_{[s,t]} x` (`TauCeti.Cadlag.pathInf`). For a Lévy process without negative jumps,
the jump at an ancestral time `s` has not yet been used up at time `t`: in the genealogy coded by
the process, the individual born at `s` is an ancestor of the individual visited at `t`, and the
part `inf_{[s,t]} x - x (s-)` of its jump that remains is the mass it still carries.

Given heights `g : ℝ≥0 → ℝ`, the *exploration measure* `TauCeti.exploration g x t` puts the
remaining mass `inf_{[s,t]} x - x (s-)` of each ancestral time `s` at height `g s`. When `g` is the
height process, it is Duquesne and Le Gall's exploration process `ρ_t` of a Lévy process without
Brownian part, and the height at time `t` is the top of `ρ_t`: the least `h ≥ 0` above which the
measure has no mass (`MeasureTheory.Measure.topHeight`).

This file proves the pathwise properties of these objects, valid on every path and for every
choice of heights:

* every ancestral time is an upward jump time of `x`
  (`TauCeti.Cadlag.leftLim_lt_of_mem_ancestorSet`), so there are countably many
  (`TauCeti.Cadlag.countable_ancestorSet`), and `t` itself is ancestral exactly when `x` jumps
  upwards at `t` (`TauCeti.Cadlag.self_mem_ancestorSet_iff`);
* for `t ≤ t'`, the ancestral times of `t'` at or before `t` are the ancestral times `s` of `t` with
  `x (s-) < inf_{[t,t']} x` (`TauCeti.Cadlag.mem_ancestorSet_iff_of_le`);
* the ancestral times and the exploration measure at `t` read the path on `[0, t]` only
  (`TauCeti.Cadlag.ancestorSet_congr`, `TauCeti.exploration_congr`), so they are unchanged by
  stopping the path at `t` (`TauCeti.Cadlag.ancestorSet_stop`, `TauCeti.exploration_stop`);
* **the mass bound** (`TauCeti.exploration_apply_univ_le`): the total mass of the exploration
  measure is at most `x t - inf_{[0,t]} x`, because the remaining masses are jumps of the
  nondecreasing function `s ↦ inf_{[s,t]} x`, which increases from `inf_{[0,t]} x` to `x t`. For
  a spectrally positive stable process the bound is an equality almost surely (Duquesne and
  Le Gall, (1.9) and (3.1)), but it can be strict: for `x s = s` and `t > 0` there are no
  ancestral times, so the mass is `0` while `x t - inf_{[0,t]} x = t`;
* the exploration measure vanishes exactly when `t` has no ancestral times
  (`TauCeti.exploration_eq_zero_iff`), and a set has mass zero exactly when it contains none of
  the heights of the ancestral times (`TauCeti.exploration_apply_eq_zero_iff`), so its top is at
  most any nonnegative upper bound of these heights (`TauCeti.topHeight_exploration_le`).

The top of a measure is nonnegative, at most every level `h ≥ 0` above which the measure has no
mass, and, when there is such a level, the measure has no mass above its top
(`MeasureTheory.Measure.measure_Ioi_topHeight`).

## Main declarations

* `TauCeti.Cadlag.ancestorSet`: the ancestral times of `t`.
* `TauCeti.exploration`: the exploration measure at heights `g`.
* `MeasureTheory.Measure.topHeight`: the top `inf {h ≥ 0 | μ (h, ∞) = 0}` of a measure on `ℝ`.
* `TauCeti.exploration_apply_univ_le`: the mass bound.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.2, Definition 1.2.2 and (1.9), p. 26, and (3.1), p. 71.
* J.-F. Le Gall and Y. Le Jan, *Branching processes in Lévy processes: the exploration process*,
  Ann. Probab. 26 (1998), 213–252, §4.3.
-/

public section

open Function Set MeasureTheory
open scoped NNReal ENNReal

/-! ### The top of a measure on heights -/

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ} {a h h₀ : ℝ}

/-- The **top** `inf {h ≥ 0 | μ (h, ∞) = 0}` of a measure `μ` on heights: the least `h ≥ 0` above
which `μ` has no mass. It is the junk value `0` when `μ` charges arbitrarily high levels. -/
noncomputable def topHeight (μ : Measure ℝ) : ℝ :=
  sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0}

theorem topHeight_def (μ : Measure ℝ) : μ.topHeight = sInf {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0} :=
  (rfl)

theorem topHeight_nonneg (μ : Measure ℝ) : 0 ≤ μ.topHeight :=
  Real.sInf_nonneg fun _ hh ↦ hh.1

/-- The top is at most every level `h ≥ 0` above which the measure has no mass. -/
theorem topHeight_le (hh : 0 ≤ h) (hμ : μ (Ioi h) = 0) : μ.topHeight ≤ h :=
  csInf_le ⟨0, fun _ hh ↦ hh.1⟩ ⟨hh, hμ⟩

@[simp] theorem topHeight_zero : (0 : Measure ℝ).topHeight = 0 :=
  le_antisymm (topHeight_le le_rfl rfl) (topHeight_nonneg 0)

/-- If a measure has no mass above some level, then it has no mass above its top. -/
theorem measure_Ioi_topHeight (hμ : μ (Ioi h₀) = 0) : μ (Ioi μ.topHeight) = 0 := by
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf (S := {h : ℝ | 0 ≤ h ∧ μ (Ioi h) = 0})
    ⟨max h₀ 0, le_max_right _ _, measure_mono_null (Ioi_subset_Ioi (le_max_left _ _)) hμ⟩
    ⟨0, fun _ hh ↦ hh.1⟩
  refine measure_mono_null (fun r (hr : μ.topHeight < r) ↦ ?_) (measure_iUnion_null fun n ↦
    (huS n).2)
  obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds hr)).exists
  exact mem_iUnion.2 ⟨n, hn⟩

/-- For a measure with no mass above some level, every half-line `(-∞, h]` with `h` at least the
top carries the whole mass. -/
theorem measure_Iic_eq_measure_univ_of_topHeight_le (hμ : μ (Ioi h₀) = 0) (hr : μ.topHeight ≤ h) :
    μ (Iic h) = μ univ := by
  rw [← measure_add_measure_compl measurableSet_Iic, compl_Iic,
    measure_mono_null (Ioi_subset_Ioi hr) (measure_Ioi_topHeight hμ), add_zero]

/-- For a measure with no mass above some level, the top is at most `h ≥ 0` exactly when the
measure has no mass above `h`. -/
theorem topHeight_le_iff (hμ : μ (Ioi h₀) = 0) (hh : 0 ≤ h) :
    μ.topHeight ≤ h ↔ μ (Ioi h) = 0 :=
  ⟨fun hle ↦ measure_mono_null (Ioi_subset_Ioi hle) (measure_Ioi_topHeight hμ),
    topHeight_le hh⟩

/-- The top is monotone, for measures absolutely continuous with respect to one with no mass
above some level. -/
theorem topHeight_mono (hμν : μ ≪ ν) (hν : ν (Ioi h₀) = 0) : μ.topHeight ≤ ν.topHeight :=
  topHeight_le (topHeight_nonneg ν) (hμν (measure_Ioi_topHeight hν))

/-- The top of the Dirac mass at a height `a` is `max a 0`. -/
@[simp] theorem topHeight_dirac (a : ℝ) : (dirac a).topHeight = max a 0 := by
  refine le_antisymm (topHeight_le (le_max_right a 0) (by simp))
    (max_le (not_lt.1 fun hlt ↦ ?_) (topHeight_nonneg _))
  have h0 := measure_Ioi_topHeight (μ := dirac a) (h₀ := a) (by simp)
  simp [hlt] at h0

end MeasureTheory.Measure

/-! ### Ancestral times -/

namespace TauCeti.Cadlag

variable {x y : Cadlag ℝ} {s t u : ℝ≥0}

/-- The **ancestral times** of `t` along a real càdlàg path `x`: the times `s ∈ (0, t]` at which
the left limit `x (s-)` lies strictly below the infimum `inf_{[s,t]} x`. -/
def ancestorSet (x : Cadlag ℝ) (t : ℝ≥0) : Set ℝ≥0 :=
  {s | 0 < s ∧ s ≤ t ∧ leftLim x s < x.pathInf s t}

theorem mem_ancestorSet :
    s ∈ x.ancestorSet t ↔ 0 < s ∧ s ≤ t ∧ leftLim x s < x.pathInf s t := Iff.rfl

/-- The time `0` has no ancestral times. -/
@[simp] theorem ancestorSet_zero (x : Cadlag ℝ) : x.ancestorSet 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ hs ↦ hs.1.not_ge hs.2.1

/-- The path jumps upwards at every ancestral time. -/
theorem leftLim_lt_of_mem_ancestorSet (hs : s ∈ x.ancestorSet t) : leftLim x s < x s :=
  hs.2.2.trans_le (x.pathInf_le le_rfl hs.2.1)

/-- A path has countably many ancestral times of `t`, since they are jump times. -/
theorem countable_ancestorSet (x : Cadlag ℝ) (t : ℝ≥0) : (x.ancestorSet t).Countable :=
  x.countable_setOf_jumpSize_pos.mono fun _ hs ↦ by
    rw [mem_ofPred_eq, jumpSize_eq_dist]
    exact dist_pos.2 (leftLim_lt_of_mem_ancestorSet hs).ne

/-- The time `t` is one of its own ancestral times exactly when `t > 0` and the path jumps
upwards at `t`. -/
theorem self_mem_ancestorSet_iff : t ∈ x.ancestorSet t ↔ 0 < t ∧ leftLim x t < x t := by
  simp [mem_ancestorSet]

/-- For `t ≤ t'`, a time `s ≤ t` is an ancestral time of `t'` exactly when it is an ancestral
time of `t` whose left limit `x (s-)` also lies below `inf_{[t,t']} x`. -/
theorem mem_ancestorSet_iff_of_le {t' : ℝ≥0} (hst : s ≤ t) (htt' : t ≤ t') :
    s ∈ x.ancestorSet t' ↔ s ∈ x.ancestorSet t ∧ leftLim x s < x.pathInf t t' := by
  simp only [mem_ancestorSet, ← x.min_pathInf_eq_pathInf hst htt', lt_min_iff]
  exact ⟨fun ⟨hs, _, h, h'⟩ ↦ ⟨⟨hs, hst, h⟩, h'⟩,
    fun ⟨⟨hs, _, h⟩, h'⟩ ↦ ⟨hs, hst.trans htt', h, h'⟩⟩

/-- The ancestral times of `t` depend only on the path on `[0, t]`. -/
theorem ancestorSet_congr (h : ∀ r ≤ t, x r = y r) : x.ancestorSet t = y.ancestorSet t := by
  ext s
  simp only [mem_ancestorSet, and_congr_right_iff]
  intro _ hst
  rw [TauCeti.leftLim_congr fun r (hr : r ≤ s) ↦ h r (hr.trans hst),
    pathInf_congr fun r _ hrt ↦ h r hrt]

/-- Stopping the path at a time `u ≥ t` does not change the ancestral times of `t`. -/
theorem ancestorSet_stop_of_le (htu : t ≤ u) : (stop u x).ancestorSet t = x.ancestorSet t :=
  ancestorSet_congr fun r hrt ↦ by rw [stop_apply, min_eq_left (hrt.trans htu)]

/-- The ancestral times of `t` read the path on `[0, t]` only. -/
@[simp] theorem ancestorSet_stop : (stop t x).ancestorSet t = x.ancestorSet t :=
  ancestorSet_stop_of_le le_rfl

/-- For a finite set `F` of ancestral times of `t` and a level `v` above `inf_{[0,t]} x` and above
`inf_{[s,t]} x` for every `s ∈ F`, the remaining masses over `F` add up to at most
`v - inf_{[0,t]} x`. By induction on the largest element `m` of `F`: every earlier infimum
`inf_{[s,t]} x` with `s < m` is at most `x (m-)`. -/
private theorem sum_pathInf_sub_leftLim_le (F : Finset (x.ancestorSet t)) {v : ℝ}
    (hv₀ : x.pathInf 0 t ≤ v) (hv : ∀ s ∈ F, x.pathInf s t ≤ v) :
    ∑ s ∈ F, (x.pathInf s t - leftLim x s) ≤ v - x.pathInf 0 t := by
  classical
  induction F using Finset.induction_on_max generalizing v with
  | empty => simpa using hv₀
  | insert m F hlt ih =>
    obtain ⟨hm₀, hmt, -⟩ := m.property
    have hF := ih (v := leftLim x m) (x.pathInf_le_leftLim hm₀ hmt)
      fun s hs ↦ x.pathInf_le_leftLim (hlt s hs) hmt
    rw [Finset.sum_insert fun hm ↦ (hlt m hm).false]
    linarith [hv m (Finset.mem_insert_self m F)]

end TauCeti.Cadlag

/-! ### The exploration measure -/

namespace TauCeti

open Cadlag

variable {g g' : ℝ≥0 → ℝ} {x y : Cadlag ℝ} {t u : ℝ≥0}

/-- The **exploration measure** at heights `g` of a real càdlàg path `x` at time `t`:
`∑ (inf_{[s,t]} x - x (s-)) δ_{g s}` over the ancestral times `s` of `t`. -/
noncomputable def exploration (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : Measure ℝ :=
  Measure.sum fun s : x.ancestorSet t ↦
    ENNReal.ofReal (x.pathInf s t - leftLim x s) • Measure.dirac (g s)

theorem exploration_def (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    exploration g x t = Measure.sum fun s : x.ancestorSet t ↦
      ENNReal.ofReal (x.pathInf s t - leftLim x s) • Measure.dirac (g s) := (rfl)

/-- The mass of a set `B` is the sum of the remaining masses of the ancestral times whose
height lies in `B`. -/
theorem exploration_apply (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) (B : Set ℝ) :
    exploration g x t B =
      ∑' s : x.ancestorSet t, ENNReal.ofReal (x.pathInf s t - leftLim x s) *
        B.indicator 1 (g s) := by
  have := (x.countable_ancestorSet t).to_subtype
  simp [exploration, Measure.sum_apply_of_countable, Measure.dirac_apply]

/-- The total mass is the sum of the remaining masses of the ancestral times. -/
theorem exploration_apply_univ (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    exploration g x t univ =
      ∑' s : x.ancestorSet t, ENNReal.ofReal (x.pathInf s t - leftLim x s) := by
  simp [exploration_apply]

/-- **The mass bound.** The total mass of the exploration measure at `t` is at most
`x t - inf_{[0,t]} x`. -/
theorem exploration_apply_univ_le (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    exploration g x t univ ≤ ENNReal.ofReal (x t - x.pathInf 0 t) := by
  rw [exploration_apply_univ, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ sub_nonneg.2 s.property.2.2.le]
  exact ENNReal.ofReal_le_ofReal <| sum_pathInf_sub_leftLim_le F
    (x.pathInf_le zero_le le_rfl) fun s _ ↦ x.pathInf_le s.property.2.1 le_rfl

instance isFiniteMeasure_exploration (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    IsFiniteMeasure (exploration g x t) :=
  ⟨(exploration_apply_univ_le g x t).trans_lt ENNReal.ofReal_lt_top⟩

/-- The exploration measure gives no mass to a set exactly when the set contains none of the
heights of the ancestral times. -/
theorem exploration_apply_eq_zero_iff {B : Set ℝ} :
    exploration g x t B = 0 ↔ ∀ s ∈ x.ancestorSet t, g s ∉ B := by
  rw [exploration_apply, tsum_eq_zero_iff]
  refine ⟨fun h s hs hgs ↦ ?_, fun hB s ↦ by simp [indicator_of_notMem (hB s s.property)]⟩
  have := h ⟨s, hs⟩
  simp only [indicator_of_mem hgs, Pi.one_apply, mul_one] at this
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hs.2.2)).ne' this

/-- The exploration measure vanishes exactly when `t` has no ancestral times. -/
theorem exploration_eq_zero_iff : exploration g x t = 0 ↔ x.ancestorSet t = ∅ := by
  rw [← Measure.measure_univ_eq_zero, exploration_apply_eq_zero_iff]
  simp [eq_empty_iff_forall_notMem]

/-- The exploration measure at time `0` is zero. -/
@[simp] theorem exploration_zero_right (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) : exploration g x 0 = 0 :=
  exploration_eq_zero_iff.2 (x.ancestorSet_zero)

/-- The top of the exploration measure is at most any bound `h ≥ 0` of the heights of the
ancestral times. -/
theorem topHeight_exploration_le {h : ℝ} (hh : 0 ≤ h) (hg : ∀ s ∈ x.ancestorSet t, g s ≤ h) :
    (exploration g x t).topHeight ≤ h :=
  Measure.topHeight_le hh <| exploration_apply_eq_zero_iff.2 fun s hs hgs ↦ (hg s hs).not_gt hgs

/-- The exploration measure at `t` depends only on the path on `[0, t]` and on the heights of
the ancestral times. -/
theorem exploration_congr (hx : ∀ r ≤ t, x r = y r) (hg : ∀ s ∈ x.ancestorSet t, g s = g' s) :
    exploration g x t = exploration g' y t := by
  ext B -
  rw [exploration_apply, exploration_apply,
    tsum_subtype (x.ancestorSet t) fun s ↦ ENNReal.ofReal (x.pathInf s t - leftLim x s) *
      B.indicator 1 (g s),
    tsum_subtype (y.ancestorSet t) fun s ↦ ENNReal.ofReal (y.pathInf s t - leftLim y s) *
      B.indicator 1 (g' s), ← ancestorSet_congr hx]
  congr 1 with s
  by_cases hs : s ∈ x.ancestorSet t
  · have hst := hs.2.1
    simp only [indicator_of_mem hs, hg s hs, pathInf_congr fun r _ hrt ↦ hx r hrt,
      TauCeti.leftLim_congr fun r (hr : r ≤ s) ↦ hx r (hr.trans hst)]
  · simp only [indicator_of_notMem hs]

/-- Stopping the path at a time `u ≥ t` does not change the exploration measure at `t`. -/
theorem exploration_stop_of_le (htu : t ≤ u) (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) :
    exploration g (stop u x) t = exploration g x t :=
  exploration_congr (fun r hrt ↦ by rw [stop_apply, min_eq_left (hrt.trans htu)])
    fun _ _ ↦ rfl

/-- The exploration measure at `t` reads the path on `[0, t]` only. -/
@[simp] theorem exploration_stop (g : ℝ≥0 → ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    exploration g (stop t x) t = exploration g x t :=
  exploration_stop_of_le le_rfl g x

end TauCeti
