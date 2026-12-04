/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Lebesgue integrals of indicators

On a null-measurable set `K`, the lower Lebesgue integral of `‖1_s - 1_t‖ₑ` is at most the
measure of `(s ∆ t) ∩ K`: the integrand is the indicator of the symmetric difference. For a step
function `∑ᵢ 1_{Aᵢ} cᵢ` over finitely many pairwise disjoint measurable sets, the lower Lebesgue
integral of `‖∑ᵢ 1_{Aᵢ} cᵢ‖ₑ ^ r`, `r > 0`, is `∑ᵢ ‖cᵢ‖ₑ ^ r μ(Aᵢ)`; for a single null-measurable
set `s`, the integral of `‖1_s c‖ₑ ^ r` is `‖c‖ₑ ^ r μ(s)`.

## Main statements

* `MeasureTheory.Measure.setLIntegral_enorm_indicator_one_sub_le`: on `K`, the `L¹` distance
  between the indicators of `s` and `t` is at most the measure of `(s ∆ t) ∩ K`.
* `MeasureTheory.lintegral_enorm_rpow_sum_indicator_const`: the integral of the `r`-th power of
  the norm of a step function over pairwise disjoint sets.
* `MeasureTheory.lintegral_enorm_rpow_indicator_const`: the integral of the `r`-th power of the
  norm of a constant times the indicator of one set.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped symmDiff

/-- On a null-measurable set `K`, the `L¹` distance between the indicators of `s` and `t` is at
most the measure of `(s ∆ t) ∩ K`. -/
theorem setLIntegral_enorm_indicator_one_sub_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (s t : Set α) {K : Set α} (hK : NullMeasurableSet K ν) :
    ∫⁻ x in K, ‖s.indicator (1 : α → ℝ) x - t.indicator 1 x‖ₑ ∂ν ≤ ν ((s ∆ t) ∩ K) := by
  simp_rw [← apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm, Pi.one_apply,
    eNorm_one]
  exact (lintegral_indicator_one_le _).trans (restrict_apply₀' hK).le

end MeasureTheory.Measure

namespace MeasureTheory

open Set

/-- **The `r`-th power of a step function over disjoint sets.** For finitely many pairwise
disjoint measurable sets `Aᵢ`, `i ∈ F`, vectors `cᵢ` and `r > 0`, the lower Lebesgue integral of
`‖∑ i ∈ F, 1_{Aᵢ} cᵢ‖ₑ ^ r` is `∑ i ∈ F, ‖cᵢ‖ₑ ^ r μ(Aᵢ)`. -/
theorem lintegral_enorm_rpow_sum_indicator_const {α ι E : Type*} [MeasurableSpace α]
    (μ : Measure α) [NormedAddCommGroup E] {F : Finset ι} {A : ι → Set α}
    (hA : ∀ i ∈ F, MeasurableSet (A i)) (hd : (F : Set ι).PairwiseDisjoint A) (c : ι → E)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x‖ₑ ^ r ∂μ = ∑ i ∈ F, ‖c i‖ₑ ^ r * μ (A i) := by
  have h (x : α) : ‖∑ i ∈ F, (A i).indicator (fun _ ↦ c i) x‖ₑ ^ r =
      ∑ i ∈ F, (A i).indicator (fun _ ↦ ‖c i‖ₑ ^ r) x := by
    by_cases hx : ∃ i ∈ F, x ∈ A i
    · obtain ⟨i, hi, hxi⟩ := hx
      have hnot (j : ι) (hj : j ∈ F) (hji : j ≠ i) : x ∉ A j := fun hxj ↦
        disjoint_left.1 (hd hj hi hji) hxj hxi
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ indicator_of_notMem (hnot j hj hji) _,
        Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ indicator_of_notMem (hnot j hj hji) _,
        indicator_of_mem hxi, indicator_of_mem hxi]
    · push Not at hx
      rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hx i hi) _,
        Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hx i hi) _, eNorm_zero,
        ENNReal.zero_rpow_of_pos hr]
  simp_rw [h]
  rw [lintegral_finsetSum _ fun i hi ↦ measurable_const.indicator (hA i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_const (hA i hi) _

/-- **The `r`-th power of a constant on one set.** For a null-measurable set `s`, a vector `c` and
`r > 0`, the lower Lebesgue integral of `‖1_s c‖ₑ ^ r` is `‖c‖ₑ ^ r μ(s)`. -/
theorem lintegral_enorm_rpow_indicator_const {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] {s : Set α} (hs : NullMeasurableSet s μ) (c : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ‖s.indicator (fun _ ↦ c) x‖ₑ ^ r ∂μ = ‖c‖ₑ ^ r * μ s := by
  have h (x : α) : ‖s.indicator (fun _ ↦ c) x‖ₑ ^ r = s.indicator (fun _ ↦ ‖c‖ₑ ^ r) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos hr]
  simp_rw [h]
  exact lintegral_indicator_const₀ hs _

end MeasureTheory
