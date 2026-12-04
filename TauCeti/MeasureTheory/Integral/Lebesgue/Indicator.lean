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
integral of `‖∑ᵢ 1_{Aᵢ} cᵢ‖ₑ ^ r`, `r > 0`, is `∑ᵢ ‖cᵢ‖ₑ ^ r μ(Aᵢ)`.

## Main statements

* `TauCeti.setLIntegral_mul_enorm_indicator_sub_indicator`: a weighted integral of the distance
  between real indicators equals the integral of the weight on their symmetric difference.
* `MeasureTheory.Measure.setLIntegral_enorm_indicator_one_sub_le`: on `K`, the `L¹` distance
  between the indicators of `s` and `t` is at most the measure of `(s ∆ t) ∩ K`.
* `MeasureTheory.lintegral_enorm_rpow_sum_indicator_const`: the integral of the `r`-th power of
  the norm of a step function over pairwise disjoint sets.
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

end MeasureTheory

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal symmDiff

/-- The weighted distance between two real indicators integrates to the weight on their
symmetric difference, restricted to the integration domain. -/
theorem setLIntegral_mul_enorm_indicator_sub_indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {W A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (g : X → ℝ≥0∞) :
    (∫⁻ x in W, g x * ‖B.indicator (1 : X → ℝ) x - A.indicator (1 : X → ℝ) x‖ₑ ∂μ) =
      ∫⁻ x in W ∩ (A ∆ B), g x ∂μ := by
  simp_rw [← Set.apply_indicator_symmDiff eNorm_neg, eNorm_indicator_eq_indicator_eNorm,
    Pi.one_apply, eNorm_one, symmDiff_comm B A, ← Set.indicator_mul_right]
  simp only [mul_one]
  rw [setLIntegral_indicator (hA.symmDiff hB), inter_comm]

end TauCeti
