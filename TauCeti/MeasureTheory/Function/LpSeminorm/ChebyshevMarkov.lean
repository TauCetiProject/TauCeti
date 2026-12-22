/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Superlevel sets and small values of `Lᵖ` functions

For `f ∈ Lᵖ` with `0 < p < ∞`, valued in a normed lattice such as `ℝ`, every superlevel set
`{ε < f}` with `ε > 0` has finite measure (`MeasureTheory.MemLp.measure_gt_lt_top`). This is
the non-quantitative Markov inequality `MeasureTheory.MemLp.meas_ge_lt_top'` stated for the
superlevel sets of `f` itself, as Mathlib's `MeasureTheory.Integrable.measure_gt_lt_top` does
for `p = 1`.

If `f ∈ Lᵖ` with `0 < p < ∞` takes values in a seminormed additive group and `s` has infinite
measure, then for every `ε > 0` there is an `x ∈ s` with `‖f x‖ < ε`. The set need not be
measurable (`MeasureTheory.MemLp.exists_mem_norm_lt_of_measure_eq_top`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- If `f ∈ Lᵖ` with `0 < p < ∞`, then for any `ε > 0` the set `{x | ε < f x}` has finite
measure. -/
theorem MemLp.measure_gt_lt_top {α β : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] [AddLeftMono β] {f : α → β}
    (hf : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {ε : β} (hε : 0 < ε) :
    μ {x | ε < f x} < ∞ :=
  lt_of_le_of_lt (measure_mono fun x (hx : ε < f x) ↦ ENNReal.coe_le_coe.2 <|
      norm_le_norm_of_abs_le_abs <| (abs_of_nonneg hε.le).symm ▸ hx.le.trans (le_abs_self (f x)))
    (hf.meas_ge_lt_top' hp_ne_zero hp_ne_top (ε := ‖ε‖₊) (by simpa using hε.ne'))

/-- On a set of infinite measure, an `Lᵖ` function with finite positive exponent takes values
of arbitrarily small norm. The set need not be measurable. -/
theorem MemLp.exists_mem_norm_lt_of_measure_eq_top {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {μ : Measure α} {f : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) {s : Set α} (hs : μ s = ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ s, ‖f x‖ < ε := by
  have hfin := hf.meas_ge_lt_top'_eNorm hp₀ hp (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε).ne' (by simp)
  by_contra! h
  apply (measure_mono (t := {x | ENNReal.ofReal ε ≤ ‖f x‖ₑ}) ?_ |>.trans_lt hfin).ne hs
  intro x hx
  simpa only [Set.mem_ofPred_eq, ofReal_norm] using ENNReal.ofReal_le_ofReal (h x hx)

end MeasureTheory
