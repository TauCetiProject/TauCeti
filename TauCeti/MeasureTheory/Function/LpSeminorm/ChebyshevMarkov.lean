/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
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

For a locally finite measure on a normed group, a set on which the identity has a finite `p`-th
moment, `0 < p < ∞`, has finite measure
(`MeasureTheory.measure_ne_top_of_memLp_id`).

Chebyshev's inequality normalized by the `Lᵖ` norm: if `p ≠ ∞` and `‖f‖_{Lᵖ}` is positive
and finite, then `μ {x | c ‖f‖_{Lᵖ} ≤ ‖f x‖} ≤ c ^ (-p)` for every `c : ℝ≥0∞`
(`MeasureTheory.meas_ge_mul_eLpNorm_le_inv_rpow`). Its closed-ball form for seminorms, which only
needs the `Lᵖ` norm to be finite, is `Seminorm.measure_compl_closedBall_mul_le`.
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

/-- A set on which the identity has a finite `p`-th moment, `0 < p < ∞`, has finite measure, for a
locally finite measure: `s` lies in `ball 0 r ∪ {r ≤ ‖x‖}` for a ball `ball 0 r` of finite
measure, and Chebyshev's inequality bounds the measure of the second part. The set need not be
measurable. -/
theorem measure_ne_top_of_memLp_id {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    {μ : Measure F} [IsLocallyFiniteMeasure μ] {s : Set F} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (h : MemLp id p (μ.restrict s)) : μ s ≠ ∞ := by
  obtain ⟨U, hU, hUfin⟩ := μ.finiteAt_nhds 0
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 := h.meas_ge_lt_top hp hp' (ε := r.toNNReal) (Real.toNNReal_pos.2 hr).ne'
  have h3 : μ.restrict s (Metric.ball (0 : F) r) < ∞ :=
    (Measure.restrict_apply_le _ _).trans_lt ((measure_mono hrU).trans_lt hUfin)
  rw [← Measure.restrict_apply_univ]
  refine ne_top_of_le_ne_top (measure_union_lt_top h1 h3).ne (measure_mono fun x _ ↦ ?_)
  by_cases hx : r.toNNReal ≤ ‖x‖₊
  · exact Or.inl hx
  · exact Or.inr (mem_ball_zero_iff.2 (Real.lt_toNNReal_iff_coe_lt.1 (not_le.1 hx)))

/-- **Chebyshev's inequality, normalized by the `Lᵖ` norm.** If `p ≠ ∞` and the `Lᵖ` norm of `f`
is positive and finite (which forces `p ≠ 0`), then the set where `‖f‖ₑ` is at least `c` times that
norm has measure at most `c⁻¹ ^ p`, for every `c : ℝ≥0∞`. -/
theorem meas_ge_mul_eLpNorm_le_inv_rpow {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] (μ : Measure α) {p : ℝ≥0∞} (hp_ne_top : p ≠ ∞) {f : α → ε}
    (hf0 : eLpNorm f p μ ≠ 0) (hf : eLpNorm f p μ ≠ ∞) (c : ℝ≥0∞) :
    μ {x | c * eLpNorm f p μ ≤ ‖f x‖ₑ} ≤ c⁻¹ ^ p.toReal := by
  have hp_ne_zero : p ≠ 0 := by
    rintro rfl
    exact hf0 (eLpNorm_exponent_zero (aestronglyMeasurable_of_eLpNorm_ne_top hf))
  have h := mul_meas_ge_le_pow_eLpNorm' μ hp_ne_zero hp_ne_top (f := f) (c * eLpNorm f p μ)
  rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, mul_comm (c ^ _), mul_assoc] at h
  have hσ0 : eLpNorm f p μ ^ p.toReal ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hf0) hf).ne'
  have hσ : eLpNorm f p μ ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hf
  rw [ENNReal.inv_rpow, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right hσ0 hσ).1 (by rwa [mul_one])

end MeasureTheory

namespace Seminorm

open MeasureTheory Set

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [MeasurableSpace E] [AddCommGroup E] [SMul 𝕜 E]
  {μ : Measure E}

/-- Chebyshev's inequality for a seminorm: for `q ∈ (0, ∞)` and `r > 0`, if the `L^q` norm of `p`
is finite, then the mass outside the `p`-ball of radius `r` times that norm is at most
`r ^ (-q)`. -/
theorem measure_compl_closedBall_mul_le (p : Seminorm 𝕜 E) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hq' : q ≠ ∞) (hσ : eLpNorm p q μ ≠ ∞) {r : ℝ} (hr : 0 < r) :
    μ (p.closedBall 0 (r * (eLpNorm p q μ).toReal))ᶜ ≤ ENNReal.ofReal (r ^ (-q.toReal)) := by
  set σ := eLpNorm p q μ
  rcases eq_or_ne σ 0 with hσ0 | hσ0
  · -- If the norm vanishes, then `p = 0` almost everywhere, so the complement of the ball is null.
    refine (measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 ((eLpNorm_eq_zero_iff hq).1 hσ0))).trans_le zero_le
    simp only [hσ0, ENNReal.toReal_zero, mul_zero, mem_compl_iff, mem_closedBall_zero,
      not_le] at hx
    simpa using hx.ne'
  calc μ (p.closedBall 0 (r * σ.toReal))ᶜ ≤ μ {x | ENNReal.ofReal r * σ ≤ ‖p x‖ₑ} :=
        measure_mono fun x hx ↦ by
          simp only [mem_compl_iff, mem_closedBall_zero, not_le] at hx
          rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (apply_nonneg p x), ← ENNReal.ofReal_toReal hσ,
            ← ENNReal.ofReal_mul hr.le]
          exact ENNReal.ofReal_le_ofReal hx.le
    _ ≤ (ENNReal.ofReal r)⁻¹ ^ q.toReal :=
        meas_ge_mul_eLpNorm_le_inv_rpow μ hq' hσ0 hσ (ENNReal.ofReal r)
    _ = ENNReal.ofReal (r ^ (-q.toReal)) := by
        rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hr]

end Seminorm
