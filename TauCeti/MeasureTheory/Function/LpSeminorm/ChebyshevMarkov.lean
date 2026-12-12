/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Finite measure of superlevel sets of `Lᵖ` functions

For `f ∈ Lᵖ` with `0 < p < ∞`, valued in a normed lattice such as `ℝ`, every superlevel set
`{ε < f}` with `ε > 0` has finite measure (`MeasureTheory.MemLp.measure_gt_lt_top`). This is
the non-quantitative Markov inequality `MeasureTheory.MemLp.meas_ge_lt_top'` stated for the
superlevel sets of `f` itself, as Mathlib's `MeasureTheory.Integrable.measure_gt_lt_top` does
for `p = 1`.

Over a measure of infinite total mass, a function in `Lᵖ` with `0 < p < ∞` is therefore small
outside a set of finite measure, so for such `X`, `Y` and nonzero constants `a`, `b` the product
`(X - a) (Y - b)` is not integrable
(`MeasureTheory.MemLp.not_integrable_sub_const_mul_sub_const`).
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

/-- Over a measure of infinite mass, if `X ∈ Lᵖ` and `Y ∈ L^q` with `0 < p, q < ∞` and `a, b ≠ 0`,
then `(X - a) (Y - b)` is not integrable. -/
theorem MemLp.not_integrable_sub_const_mul_sub_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {p q : ℝ≥0∞} (hX : MemLp X p P) (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hY : MemLp Y q P) (hq : q ≠ 0) (hq' : q ≠ ∞) (hP : ¬IsFiniteMeasure P) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬Integrable (fun ω ↦ (X ω - a) * (Y ω - b)) P := by
  intro hint
  have hP' : P Set.univ = ⊤ := by simpa [isFiniteMeasure_iff, lt_top_iff_ne_top] using hP
  have hεa : (‖a‖₊ / 2 : NNReal) ≠ 0 := by simpa using ha
  have hεb : (‖b‖₊ / 2 : NNReal) ≠ 0 := by simpa using hb
  -- Outside the three sets below, `|X - a| ≥ |a| / 2`, `|Y - b| ≥ |b| / 2` and
  -- `|(X - a) (Y - b)| < |a| |b| / 4`, which is impossible; so they cover the whole space.
  have h1 := (memLp_one_iff_integrable.2 hint).meas_ge_lt_top' one_ne_zero ENNReal.one_ne_top
    (ε := ((‖a‖₊ / 2) * (‖b‖₊ / 2) : NNReal)) (by simpa using mul_ne_zero hεa hεb)
  have h2 := hX.meas_ge_lt_top hp hp' hεa
  have h3 := hY.meas_ge_lt_top hq hq' hεb
  have key := ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h1, h2⟩, h3⟩)
  refine key.ne (eq_top_mono (measure_mono fun ω _ ↦ ?_) hP')
  by_contra hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe] at hω
  push_cast [Real.norm_eq_abs, abs_mul] at hω
  obtain ⟨⟨hg, hs⟩, ht⟩ := hω
  have a1 : |a| / 2 ≤ |X ω - a| := by
    linarith [abs_sub_abs_le_abs_sub a (X ω), abs_sub_comm a (X ω)]
  have a2 : |b| / 2 ≤ |Y ω - b| := by
    linarith [abs_sub_abs_le_abs_sub b (Y ω), abs_sub_comm b (Y ω)]
  exact hg.not_ge (mul_le_mul a1 a2 (by positivity) (abs_nonneg _))

end MeasureTheory
