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
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Lebesgue integrals of indicators

On a null-measurable set `K`, the lower Lebesgue integral of `‖1_s - 1_t‖ₑ` is at most the
measure of `(s ∆ t) ∩ K`: the integrand is the indicator of the symmetric difference. For a step
function `∑ᵢ 1_{Aᵢ} cᵢ` over finitely many pairwise disjoint measurable sets, the lower Lebesgue
integral of `‖∑ᵢ 1_{Aᵢ} cᵢ‖ₑ ^ r`, `r > 0`, is `∑ᵢ ‖cᵢ‖ₑ ^ r μ(Aᵢ)`.

For countably many pairwise disjoint measurable sets `Qᵢ` and a function `g`, at most one of the
pieces `1_{Qᵢ} g` is nonzero at each point. So for `0 < r` and `0 < p` the `ℓʳ` sum of the pieces
satisfies `(∑' i, ‖1_{Qᵢ} g‖ₑ ^ r) ^ (p / r) = 1_{⋃ i, Qᵢ} ‖g‖ₑ ^ p`, and its lower Lebesgue
integral is the integral of `‖g‖ₑ ^ p` over `⋃ i, Qᵢ`. Likewise the `ℓʳ` sum of the family
`Pi.single i g`, with one nonzero member, is `‖g‖ₑ ^ r`.

## Main statements

* `MeasureTheory.Measure.setLIntegral_enorm_indicator_one_sub_le`: on `K`, the `L¹` distance
  between the indicators of `s` and `t` is at most the measure of `(s ∆ t) ∩ K`.
* `MeasureTheory.lintegral_enorm_rpow_sum_indicator_const`: the integral of the `r`-th power of
  the norm of a step function over pairwise disjoint sets.
* `TauCeti.rpow_tsum_eNorm_indicator_rpow`, `TauCeti.lintegral_rpow_tsum_eNorm_indicator_rpow`:
  the `ℓʳ` sum of the pieces of a function on pairwise disjoint sets, pointwise and integrated.
* `TauCeti.tsum_eNorm_pi_single_rpow`, `TauCeti.lintegral_rpow_tsum_eNorm_pi_single`: the `ℓʳ`
  sum of the family `Pi.single i g`, pointwise and integrated.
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

open Function MeasureTheory Set
open scoped ENNReal

variable {α ι F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]

/-- For `0 < r`, the `r`-th power of `‖1_s g‖ₑ` is the indicator of `s` applied to `‖g‖ₑ ^ r`. -/
theorem eNorm_indicator_rpow (s : Set α) (g : α → F) {r : ℝ} (hr : 0 < r) (x : α) :
    ‖s.indicator g x‖ₑ ^ r = s.indicator (fun y => ‖g y‖ₑ ^ r) x := by
  by_cases hx : x ∈ s <;> simp [hx, ENNReal.zero_rpow_of_pos hr]

/-- For pairwise disjoint sets `Qᵢ`, at most one of the pieces `1_{Qᵢ} g` is nonzero at each point,
so their `ℓʳ` sum is the `r`-th power of `‖1_{⋃ i, Qᵢ} g‖ₑ`. -/
theorem tsum_eNorm_indicator_rpow {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q)) (g : α → F)
    {r : ℝ} (hr : 0 < r) (x : α) :
    ∑' i, ‖(Q i).indicator g x‖ₑ ^ r = ‖(⋃ i, Q i).indicator g x‖ₑ ^ r := by
  simp_rw [eNorm_indicator_rpow _ g hr, indicator_iUnion_of_pairwise_disjoint Q hQ]

/-- For pairwise disjoint sets `Qᵢ`, `0 < r` and `0 < p`, the `Lᵖ(ℓʳ)` integrand
`(∑' i, ‖1_{Qᵢ} g‖ₑ ^ r) ^ (p / r)` of the pieces of `g` is the indicator of `⋃ i, Qᵢ` applied
to `‖g‖ₑ ^ p`. -/
theorem rpow_tsum_eNorm_indicator_rpow {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q))
    (g : α → F) {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (x : α) :
    (∑' i, ‖(Q i).indicator g x‖ₑ ^ r) ^ (p / r) =
      (⋃ i, Q i).indicator (fun y => ‖g y‖ₑ ^ p) x := by
  rw [tsum_eNorm_indicator_rpow hQ g hr, ENNReal.rpow_rpow_div hr.ne', eNorm_indicator_rpow _ g hp]

/-- For countably many pairwise disjoint measurable sets `Qᵢ`, `0 < r` and `0 < p`, the integral
of the `Lᵖ(ℓʳ)` integrand of the pieces `1_{Qᵢ} g` of `g` is the integral of `‖g‖ₑ ^ p` over
`⋃ i, Qᵢ`. -/
theorem lintegral_rpow_tsum_eNorm_indicator_rpow [MeasurableSpace α] (μ : Measure α) [Countable ι]
    {Q : ι → Set α} (hQ : Pairwise (Disjoint on Q)) (hQm : ∀ i, MeasurableSet (Q i)) (g : α → F)
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    ∫⁻ x, (∑' i, ‖(Q i).indicator g x‖ₑ ^ r) ^ (p / r) ∂μ = ∫⁻ x in ⋃ i, Q i, ‖g x‖ₑ ^ p ∂μ := by
  simp_rw [rpow_tsum_eNorm_indicator_rpow hQ g hr hp]
  exact lintegral_indicator (MeasurableSet.iUnion hQm) _

/-- For `0 < r`, the `ℓʳ` sum of the family `Pi.single i g` is the `r`-th power of `‖g‖ₑ`. -/
theorem tsum_eNorm_pi_single_rpow [DecidableEq ι] (i : ι) (g : α → F) {r : ℝ} (hr : 0 < r)
    (x : α) : ∑' j, ‖(Pi.single i g : ι → α → F) j x‖ₑ ^ r = ‖g x‖ₑ ^ r :=
  (tsum_congr fun j => Pi.apply_single (fun _ (h : α → F) => ‖h x‖ₑ ^ r)
    (fun _ => by simp [ENNReal.zero_rpow_of_pos hr]) i g j).trans (tsum_pi_single _ _)

/-- For `0 < r`, the integral of the `Lᵖ(ℓʳ)` integrand of the family `Pi.single i g` is
`∫⁻ ‖g‖ₑ ^ p`. -/
theorem lintegral_rpow_tsum_eNorm_pi_single [MeasurableSpace α] (μ : Measure α) [DecidableEq ι]
    (i : ι) (g : α → F) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∫⁻ x, (∑' j, ‖(Pi.single i g : ι → α → F) j x‖ₑ ^ r) ^ (p / r) ∂μ = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  simp_rw [tsum_eNorm_pi_single_rpow i g hr, ENNReal.rpow_rpow_div hr.ne']

end TauCeti
