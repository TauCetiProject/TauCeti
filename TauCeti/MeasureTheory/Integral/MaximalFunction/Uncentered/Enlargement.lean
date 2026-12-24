/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic
import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.Indicator

/-!
# The enlargement of a set by the maximal function

Let `μ` be a measure on a pseudometric space `X`. The **maximal enlargement** of a set `s ⊆ X` is
`s* = {x | 1 / 2 < M_u 1_s x}`, where `M_u` is the uncentred maximal function
(`TauCeti.uncenteredMaximalFunction`): a point lies in `s*` when it lies in a ball of which `s`
covers more than one half, in the sense of averages. Stopping-time arguments with level sets
`s` use two properties of `s*`. Its measure is not much larger than that of `s` if `μ` is doubling,
and a ball of finite measure that is not contained in `s*` has at least half of its measure
outside `s`.

## Main definition

* `TauCeti.maximalEnlargement`: the maximal enlargement of a set.

## Main results

* `TauCeti.isOpen_maximalEnlargement`, `TauCeti.maximalEnlargement_mono`: the enlargement is open
  and monotone in the set.
* `TauCeti.IsDoubling.measure_maximalEnlargement_le`: `μ s* ≤ 2 D² μ s` if `μ` is doubling with
  constant `D`.
* `TauCeti.measure_ball_le_two_mul_measure_sdiff_of_not_subset_maximalEnlargement`: a ball `B` of
  finite measure with `B ⊄ s*` has `μ B ≤ 2 μ (B \ s)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {s t : Set X}

/-- The **maximal enlargement** `{x | 1 / 2 < M_u 1_s x}` of a set `s`, where `M_u` is the uncentred
maximal function for `μ`. -/
noncomputable def maximalEnlargement (μ : Measure X) (s : Set X) : Set X :=
  {x | 1 / 2 < uncenteredMaximalFunction μ (s.indicator (1 : X → ℝ)) x}

/-- A point lies in the maximal enlargement of `s` when the uncentred maximal function of the
indicator function of `s` exceeds `1 / 2` there. -/
@[simp]
theorem mem_maximalEnlargement {x : X} :
    x ∈ maximalEnlargement μ s ↔
      1 / 2 < uncenteredMaximalFunction μ (s.indicator (1 : X → ℝ)) x := Iff.rfl

/-- The maximal enlargement is monotone in the set. -/
theorem maximalEnlargement_mono (h : s ⊆ t) :
    maximalEnlargement μ s ⊆ maximalEnlargement μ t := fun x hx =>
  mem_maximalEnlargement.2 <| (mem_maximalEnlargement.1 hx).trans_le <|
    uncenteredMaximalFunction_mono_ae <| .of_forall fun y => by
      by_cases hy : y ∈ s
      · simp [indicator_of_mem hy, indicator_of_mem (h hy)]
      · simp [indicator_of_notMem hy]

/-- The maximal enlargement of every set is open. -/
theorem isOpen_maximalEnlargement (μ : Measure X) (s : Set X) :
    IsOpen (maximalEnlargement μ s) :=
  (lowerSemicontinuous_uncenteredMaximalFunction μ _).isOpen_preimage (1 / 2)

/-- **The measure of the maximal enlargement.** If open sets are measurable and `μ` is doubling with
constant `D`, then the maximal enlargement of every set `s`, measurable or not, has measure at most
`2 D² μ s`. -/
theorem IsDoubling.measure_maximalEnlargement_le [OpensMeasurableSpace X] {D : ℝ≥0}
    (hD : IsDoubling μ D) (s : Set X) :
    μ (maximalEnlargement μ s) ≤ 2 * D ^ 2 * μ s := by
  have hs : ∫⁻ x, ‖s.indicator (1 : X → ℝ) x‖ₑ ∂μ ≤ μ s := by
    simp_rw [eNorm_indicator_eq_indicator_eNorm, Pi.one_apply, eNorm_one]
    exact (lintegral_indicator_const_le s 1).trans_eq (one_mul _)
  calc μ (maximalEnlargement μ s) = 2 * (1 / 2 * μ (maximalEnlargement μ s)) := by
        rw [one_div, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (D ^ 2 * ∫⁻ x, ‖s.indicator (1 : X → ℝ) x‖ₑ ∂μ) :=
        mul_le_mul' le_rfl (mul_meas_lt_uncenteredMaximalFunction_le hD _ _)
    _ ≤ 2 * (D ^ 2 * μ s) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
    _ = 2 * D ^ 2 * μ s := (mul_assoc _ _ _).symm

/-- **Balls that leave the maximal enlargement.** Let open sets be measurable, and let `B` be an
open ball of finite measure that is not contained in the maximal enlargement of `s`. Then
`μ B ≤ 2 μ (B \ s)`, for every set `s`, measurable or not. -/
theorem measure_ball_le_two_mul_measure_sdiff_of_not_subset_maximalEnlargement
    [OpensMeasurableSpace X] {y : X} {r : ℝ} (hμ : μ (ball y r) ≠ ∞)
    (h : ¬ ball y r ⊆ maximalEnlargement μ s) : μ (ball y r) ≤ 2 * μ (ball y r \ s) := by
  obtain ⟨x, hx, hxs⟩ := not_subset.1 h
  -- `v` is a measurable part of `s`, and `B \ v` has the same measure as `B \ s`.
  let v := ball y r \ toMeasurable μ (ball y r \ s)
  have hv : MeasurableSet v := measurableSet_ball.diff (measurableSet_toMeasurable _ _)
  have hvs : v ⊆ s := fun z hz =>
    by_contra fun hzs => hz.2 (subset_toMeasurable _ _ ⟨hz.1, hzs⟩)
  have hM : uncenteredMaximalFunction μ (v.indicator (1 : X → ℝ)) x ≤ 1 / 2 :=
    not_lt.1 fun hlt => hxs (maximalEnlargement_mono hvs (mem_maximalEnlargement.2 hlt))
  have hle : μ (ball y r \ v) ≤ μ (ball y r \ s) :=
    (measure_mono fun z (hz : z ∈ ball y r \ v) =>
      by_contra fun hzt => ((mem_sdiff z).mp hz).2 ⟨((mem_sdiff z).mp hz).1, hzt⟩).trans_eq
      (measure_toMeasurable _)
  exact (hv.nullMeasurableSet
    |>.measure_ball_le_two_mul_measure_sdiff_of_uncenteredMaximalFunction_indicator_le_half
      hμ hx hM).trans (mul_le_mul' le_rfl hle)

end TauCeti
