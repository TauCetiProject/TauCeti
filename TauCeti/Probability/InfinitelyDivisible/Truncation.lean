/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# The truncation `x 1{|x| ≤ 1}`

The truncation at level `1` used by Lévy–Khintchine triplets and by infinitesimal triangular
arrays: `truncOne x` is `x` on `[-1, 1]` and `0` outside.

## Main definitions

* `Real.truncOne x`: the truncation `x 1{|x| ≤ 1}`.

## Main results

* `Real.truncOne_of_abs_le_one`, `Real.truncOne_of_one_lt_abs`: the two branches, as simp lemmas.
* `Real.abs_truncOne_le_one`, `Real.abs_truncOne_le_abs`: the truncation is bounded by `1` and
  by `|x|`.
* `Real.measurable_truncOne`: the truncation is measurable.
* `Real.continuousAt_truncOne`: it is continuous away from `|x| = 1`.
* `AEMeasurable.memLp_truncOne_comp`: the truncation of an almost everywhere measurable variable is
  in every `Lp` space of a finite measure, so it has a mean and a variance.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151, and Theorem 7.14, p. 157 (with `h = 1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Real

/-- The truncation `x 1{|x| ≤ 1}`: `x` on `[-1, 1]` and `0` outside. -/
def truncOne (x : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator id x

/-- The defining formula of `truncOne`. -/
theorem truncOne_def (x : ℝ) : truncOne x = (Icc (-1 : ℝ) 1).indicator id x := (rfl)

/-- `truncOne x` is `x` if `|x| ≤ 1` and `0` otherwise. -/
theorem truncOne_eq_ite (x : ℝ) : truncOne x = if |x| ≤ 1 then x else 0 := by
  simp [truncOne_def, indicator_apply, abs_le]

/-- `truncOne x = x` for `|x| ≤ 1`. -/
@[simp]
theorem truncOne_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : truncOne x = x := by
  simp [truncOne_eq_ite, hx]

/-- `truncOne x = 0` for `1 < |x|`. -/
@[simp]
theorem truncOne_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : truncOne x = 0 := by
  simp [truncOne_eq_ite, hx.not_ge]

/-- The truncation is bounded by `1`: `|truncOne x| ≤ 1`. -/
theorem abs_truncOne_le_one (x : ℝ) : |truncOne x| ≤ 1 := by
  rw [← norm_eq_abs, truncOne_def, norm_indicator_eq_indicator_norm]
  exact indicator_apply_le' (fun hx ↦ by simpa [abs_le] using hx) fun _ ↦ zero_le_one

/-- The truncation does not increase the absolute value: `|truncOne x| ≤ |x|`. -/
theorem abs_truncOne_le_abs (x : ℝ) : |truncOne x| ≤ |x| := by
  simpa only [norm_eq_abs, truncOne_def, id_eq] using
    norm_indicator_le_norm_self (s := Icc (-1 : ℝ) 1) id x

/-- The truncation is measurable. -/
@[fun_prop]
theorem measurable_truncOne : Measurable truncOne :=
  measurable_id.indicator measurableSet_Icc

/-- The truncation is continuous away from the boundary `|x| = 1`. -/
@[fun_prop]
theorem continuousAt_truncOne {x : ℝ} (hx : |x| ≠ 1) : ContinuousAt truncOne x := by
  rcases hx.lt_or_gt with hx | hx
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact truncOne_of_abs_le_one hy.le
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact truncOne_of_one_lt_abs hy

end Real

/-- The truncation `Real.truncOne ∘ X` of an almost everywhere measurable variable is in every
`Lp` space of a finite measure; in particular it is integrable and square-integrable. -/
theorem AEMeasurable.memLp_truncOne_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ Real.truncOne (X ω)) p μ :=
  MemLp.of_bound (Real.measurable_truncOne.comp_aemeasurable hX).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using Real.abs_truncOne_le_one (X ω))
