/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Occupation approximations of a gap function

For a function `g : ℝ≥0 → ℝ`, a time `t` and `ε`, the *occupation approximation*
`TauCeti.occupationApprox ε g t = ε⁻¹ Leb {s ∈ [0, t] | g s < ε}` is the normalized time spent
before `t` within `ε` of the zero level by `g`. In applications `g` is a nonnegative *gap*
between a path and a functional of it, and the limit of the approximation as `ε → 0` is a local
time of the gap at `0`. The occupation approximation of the height process
(`TauCeti.heightApprox`) and of the local time at the supremum (`TauCeti.supApprox`) are of this
form.

This file proves the properties shared by all occupation approximations:

* it reads `g` on `[0, t]` only (`TauCeti.occupationApprox_congr`);
* it is measurable in a parameter on which `g` depends jointly measurably
  (`TauCeti.measurable_occupationApprox`);
* it is at most `t / ε` for `ε ≥ 0`, and zero for `ε = 0` or at time `0`;
* for a gap that is nonnegative on `[0, t]`, it is nonnegative and zero for `ε ≤ 0`.

## Main declarations

* `TauCeti.occupationApprox`: the occupation approximation.
* `TauCeti.occupationApprox_congr`: it reads `g` before `t`.
* `TauCeti.measurable_occupationApprox`: measurability in a parameter.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

/-- The **occupation approximation** `ε⁻¹ Leb {s ∈ [0, t] | g s < ε}` of a function
`g : ℝ≥0 → ℝ`. Times are read on `ℝ` with Lebesgue measure. -/
noncomputable def occupationApprox (ε : ℝ) (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g s.toNNReal < ε}).toReal / ε

variable {ε : ℝ} {g g' : ℝ≥0 → ℝ} {t : ℝ≥0}

theorem occupationApprox_def (ε : ℝ) (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    occupationApprox ε g t =
      (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g s.toNNReal < ε}).toReal / ε := (rfl)

/-- A gap that is nonnegative on `[0, t]` is never below `ε ≤ 0` there, so the approximation
vanishes. -/
theorem occupationApprox_of_nonpos (hg : ∀ s ≤ t, 0 ≤ g s) (hε : ε ≤ 0) :
    occupationApprox ε g t = 0 := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g s.toNNReal < ε} = ∅ :=
    eq_empty_of_forall_notMem fun s hs ↦
      (hs.2.trans_le hε).not_ge (hg _ (Real.toNNReal_le_iff_le_coe.2 hs.1.2))
  rw [occupationApprox, hset, measure_empty, ENNReal.toReal_zero, zero_div]

@[simp] theorem occupationApprox_zero_left (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    occupationApprox 0 g t = 0 :=
  div_zero _

/-- At time `0` the interval `[0, 0]` is a single point, of Lebesgue measure zero. -/
@[simp] theorem occupationApprox_zero_right (ε : ℝ) (g : ℝ≥0 → ℝ) :
    occupationApprox ε g 0 = 0 := by
  rw [occupationApprox, measure_mono_null (sep_subset _ _) (by simp), ENNReal.toReal_zero,
    zero_div]

theorem occupationApprox_nonneg (hg : ∀ s ≤ t, 0 ≤ g s) (ε : ℝ) :
    0 ≤ occupationApprox ε g t := by
  rcases le_or_gt ε 0 with hε | hε
  · exact (occupationApprox_of_nonpos hg hε).ge
  · exact div_nonneg ENNReal.toReal_nonneg hε.le

/-- The occupation approximation at time `t` is at most `t / ε`. -/
theorem occupationApprox_le_div (hε : 0 ≤ ε) (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    occupationApprox ε g t ≤ t / ε := by
  refine div_le_div_of_nonneg_right ?_ hε
  calc (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g s.toNNReal < ε}).toReal
      ≤ (volume (Icc 0 (t : ℝ))).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono (sep_subset _ _))
    _ = t := by simp

/-- The occupation approximation at time `t` depends only on `g` on `[0, t]`. -/
theorem occupationApprox_congr (h : ∀ s ≤ t, g s = g' s) (ε : ℝ) :
    occupationApprox ε g t = occupationApprox ε g' t := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g s.toNNReal < ε} =
      {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ g' s.toNNReal < ε} := by
    ext s
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hs
    rw [h _ (Real.toNNReal_le_iff_le_coe.2 hs.2)]
  rw [occupationApprox, occupationApprox, hset]

/-- The occupation approximation at a fixed time is measurable in a parameter on which the gap
depends jointly measurably with time. -/
theorem measurable_occupationApprox {α : Type*} [MeasurableSpace α] {G : α → ℝ≥0 → ℝ}
    (hG : Measurable fun p : α × ℝ≥0 ↦ G p.1 p.2) (ε : ℝ) (t : ℝ≥0) :
    Measurable fun a ↦ occupationApprox ε (G a) t := by
  have hM : MeasurableSet {p : α × ℝ | p.2 ∈ Icc 0 (t : ℝ) ∧ G p.1 p.2.toNNReal < ε} :=
    (measurable_snd measurableSet_Icc).inter <| measurableSet_lt
      (hG.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)) measurable_const
  exact ((measurable_measure_prodMk_left hM).ennreal_toReal).div_const ε

end TauCeti
