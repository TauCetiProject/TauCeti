/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
import TauCeti.Probability.Process.SkorokhodSpace.Extrema

/-!
# The occupation approximation of the local time at the supremum

For a real càdlàg path `x`, a time `t` and `ε`, the *occupation approximation*
`TauCeti.supApprox ε x t = ε⁻¹ Leb {s ∈ [0, t] | S s - x s < ε}` measures the time spent before
`t` within `ε` of the running supremum `S = TauCeti.Cadlag.runningSup x`. For a spectrally
positive stable process, the drawdown `S - x` has a local time at `0`, and with the
normalization of Duquesne and Le Gall it is the limit in probability of `supApprox ε x t` as
`ε → 0` (Duquesne–Le Gall, Lemma 1.1.3). Read on the path reversed at `t`, the same quantity is
the occupation approximation of the height process (`TauCeti.heightApprox_eq_supApprox_reverseAt`).

This file proves the deterministic properties of the approximation, valid on every path:

* it reads the path on `[0, t]` only (`TauCeti.supApprox_congr`), so it is unchanged by stopping
  the path at `t` (`TauCeti.supApprox_stop`);
* it is Borel measurable in the path (`TauCeti.measurable_supApprox`);
* it is nonnegative, at most `t / ε`, and zero for `ε ≤ 0` or at time `0`.

## Main declarations

* `TauCeti.supApprox`: the occupation approximation.
* `TauCeti.supApprox_stop`, `TauCeti.supApprox_congr`: it reads the path before `t`.
* `TauCeti.measurable_supApprox`: measurability in the path.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, Lemma 1.1.3, p. 23.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti

open Cadlag

/-- The **occupation approximation** of the local time at the supremum,
`ε⁻¹ Leb {s ∈ [0, t] | S s - x s < ε}`, for a real càdlàg path `x` with running supremum `S`.
Times are read on `ℝ` with Lebesgue measure. It is `0` when `ε ≤ 0`
(`TauCeti.supApprox_of_nonpos`). -/
noncomputable def supApprox (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : ℝ :=
  (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x.runningSup s.toNNReal - x s.toNNReal < ε}).toReal / ε

variable {ε : ℝ} {x y : Cadlag ℝ} {t : ℝ≥0}

theorem supApprox_def (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε x t =
      (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x.runningSup s.toNNReal - x s.toNNReal < ε}).toReal /
        ε := (rfl)

/-- For `ε ≤ 0` the path is never within `ε` of its running supremum, so the approximation
vanishes. -/
theorem supApprox_of_nonpos (hε : ε ≤ 0) (x : Cadlag ℝ) (t : ℝ≥0) : supApprox ε x t = 0 := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x.runningSup s.toNNReal - x s.toNNReal < ε} = ∅ :=
    eq_empty_of_forall_notMem fun s hs ↦
      (hs.2.trans_le hε).not_ge (sub_nonneg.2 (x.self_le_runningSup _))
  rw [supApprox, hset, measure_empty, ENNReal.toReal_zero, zero_div]

@[simp] theorem supApprox_zero_left (x : Cadlag ℝ) (t : ℝ≥0) : supApprox 0 x t = 0 :=
  supApprox_of_nonpos le_rfl x t

/-- At time `0` the interval `[0, 0]` is a single point, of Lebesgue measure zero. -/
@[simp] theorem supApprox_zero_right (ε : ℝ) (x : Cadlag ℝ) : supApprox ε x 0 = 0 := by
  rw [supApprox, measure_mono_null (sep_subset _ _) (by simp), ENNReal.toReal_zero, zero_div]

theorem supApprox_nonneg (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : 0 ≤ supApprox ε x t := by
  rcases le_or_gt ε 0 with hε | hε
  · exact (supApprox_of_nonpos hε x t).ge
  · exact div_nonneg ENNReal.toReal_nonneg hε.le

/-- The occupation approximation at time `t` is at most `t / ε`. -/
theorem supApprox_le_div (hε : 0 ≤ ε) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε x t ≤ t / ε := by
  refine div_le_div_of_nonneg_right ?_ hε
  calc (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧
        x.runningSup s.toNNReal - x s.toNNReal < ε}).toReal
      ≤ (volume (Icc 0 (t : ℝ))).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono (sep_subset _ _))
    _ = t := by simp

/-- The occupation approximation at time `t` depends only on the path on `[0, t]`. -/
theorem supApprox_congr (h : ∀ s ≤ t, x s = y s) (ε : ℝ) :
    supApprox ε x t = supApprox ε y t := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x.runningSup s.toNNReal - x s.toNNReal < ε} =
      {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ y.runningSup s.toNNReal - y s.toNNReal < ε} := by
    ext s
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    rw [h _ hst, runningSup_congr fun r hr ↦ h r (hr.trans hst)]
  rw [supApprox, supApprox, hset]

/-- Stopping the path at a time `u ≥ t` does not change the occupation approximation at `t`. -/
theorem supApprox_stop_of_le {u : ℝ≥0} (htu : t ≤ u) (ε : ℝ) (x : Cadlag ℝ) :
    supApprox ε (stop u x) t = supApprox ε x t :=
  supApprox_congr (fun s hst ↦ by rw [stop_apply, min_eq_left (hst.trans htu)]) ε

/-- The occupation approximation at time `t` reads the path on `[0, t]` only. -/
@[simp] theorem supApprox_stop (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    supApprox ε (stop t x) t = supApprox ε x t :=
  supApprox_stop_of_le le_rfl ε x

/-- The occupation approximation at a fixed time is Borel measurable in the path. -/
theorem measurable_supApprox (ε : ℝ) (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ supApprox ε x t := by
  have hs : Measurable fun p : Cadlag ℝ × ℝ ↦ (p.1, p.2.toNNReal) :=
    measurable_fst.prodMk measurable_snd.real_toNNReal
  have hS : Measurable fun p : Cadlag ℝ × ℝ ↦ p.1.runningSup p.2.toNNReal :=
    measurable_eval₂.comp ((continuous_runningSup.measurable.comp measurable_fst).prodMk
      measurable_snd.real_toNNReal)
  have hM : MeasurableSet {p : Cadlag ℝ × ℝ |
      p.2 ∈ Icc 0 (t : ℝ) ∧ p.1.runningSup p.2.toNNReal - p.1 p.2.toNNReal < ε} :=
    (measurable_snd measurableSet_Icc).inter <|
      measurableSet_lt (hS.sub (measurable_eval₂.comp hs)) measurable_const
  exact ((measurable_measure_prodMk_left hM).ennreal_toReal).div_const ε

end TauCeti
