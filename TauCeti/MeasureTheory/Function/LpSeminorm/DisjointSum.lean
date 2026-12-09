/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# `Lᵖ` seminorms of functions constant on disjoint cells

Let `A i`, for `i` in a finite type, be pairwise disjoint measurable sets. A function that takes
the value `c i` on `A i` and vanishes off their union is the finite sum of indicators
`∑ i, 𝟙_{A i} c i`. Its `Lᵖ` seminorm is a weighted `ℓᵖ` norm of the values:

* `(∑ i, μ (A i) * c i ^ p) ^ (1 / p)` for `0 < p < ∞`
  (`TauCeti.eLpNorm_sum_indicator_const`);
* the largest `c i` over the cells of positive measure for `p = ∞`
  (`TauCeti.eLpNorm_top_sum_indicator_const`).

It is finite when the values are finite and the cells have finite measure
(`TauCeti.eLpNorm_sum_indicator_const_ne_top`).

Consequently, when the values `y i t` also depend on a second variable `t`, taking the `Lᵖ`
seminorm first in `t` or first on the cells gives the same mixed seminorm, for every exponent
(`TauCeti.eLpNorm_eLpNorm_sum_indicator`): the cells of positive measure behave like the points of
a weighted finite measure. For classes in `Lᵖ(μ; E)`, the extended norm of
`∑ i, indicatorConstLp p (A i) (c i)` is the `Lᵖ` seminorm of the cell function of the norms
`‖c i‖ₑ` (`TauCeti.eNorm_sum_indicatorConstLp`).

These identities compute norms of functions that are constant on the cells of a finite partition
in mixed `Lᵖ` spaces, such as the weighted norms of mean representations in the Bochner couple
`(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [Fintype ι] {A : ι → Set α}

/-- On pairwise disjoint sets, a map `φ` with `φ 0 = 0` passes through a finite sum of indicators
of constants. -/
theorem comp_sum_indicator {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → M) {φ : M → N} (hφ : φ 0 = 0) (a : α) :
    φ (∑ i, (A i).indicator (fun _ ↦ c i) a) = ∑ i, (A i).indicator (fun _ ↦ φ (c i)) a := by
  by_cases ha : ∃ k, a ∈ A k
  · obtain ⟨k, hk⟩ := ha
    rw [Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ k) hk,
      Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ k) hk]
  · simp only [not_exists] at ha
    simp [ha, hφ]

variable [MeasurableSpace α] {μ : Measure α}

/-- A function constant on finitely many measurable sets is measurable. -/
theorem measurable_sum_indicator_const (hA : ∀ i, MeasurableSet (A i)) (c : ι → ℝ≥0∞) :
    Measurable fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (hA i)

/-- A function taking finitely many finite values on sets of finite measure, and vanishing off
their union, has finite `Lᵖ` seminorm for every exponent. -/
theorem eLpNorm_sum_indicator_const_ne_top (hA : ∀ i, MeasurableSet (A i))
    (hμA : ∀ i, μ (A i) ≠ ∞) {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) p μ ≠ ∞ := by
  have hU : μ (⋃ i, A i) ≠ ∞ := ((measure_iUnion_fintype_le μ A).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ ↦ (hμA i).lt_top)).ne
  refine ne_top_of_le_ne_top ?_ ((eLpNorm_mono_eNorm
    (measurable_sum_indicator_const hA c).aestronglyMeasurable fun a ↦ ?_).trans
      (eLpNorm_indicator_const_le (∑ i, c i) p (MeasurableSet.iUnion hA).nullMeasurableSet))
  · exact ENNReal.mul_ne_top (by simpa using hc)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hU)
  · simp only [eNorm_eq_self]
    by_cases ha : a ∈ ⋃ i, A i
    · rw [Set.indicator_of_mem ha]
      exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) a
    · simp only [Set.mem_iUnion, not_exists] at ha
      simp [ha]

/-- For `0 < p < ∞`, the `Lᵖ` seminorm of the function equal to `c i` on the pairwise disjoint
measurable sets `A i` and to `0` off their union is `(∑ i, μ (A i) * c i ^ p) ^ (1 / p)`. -/
theorem eLpNorm_sum_indicator_const {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) p μ =
      (∑ i, μ (A i) * c i ^ p.toReal) ^ p.toReal⁻¹ := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
    (measurable_sum_indicator_const hA c).aestronglyMeasurable, one_div]
  congr 1
  simp_rw [eNorm_eq_self, comp_sum_indicator hd c (φ := (· ^ p.toReal))
    (ENNReal.zero_rpow_of_pos hp')]
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_indicator_const (hA i), mul_comm]

/-- The `L^∞` seminorm of the function equal to `c i` on the pairwise disjoint measurable sets
`A i` and to `0` off their union is the largest `c i` over the sets of positive measure. -/
theorem eLpNorm_top_sum_indicator_const (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → ℝ≥0∞) :
    eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) ∞ μ =
      ⨆ (i) (_ : μ (A i) ≠ 0), c i := by
  rw [eLpNorm_exponent_top (measurable_sum_indicator_const hA c).aestronglyMeasurable,
    eLpNormEssSup_eq_essSup_eNorm]
  simp_rw [eNorm_eq_self]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun i hi ↦ ?_)
  · -- almost every point lies in no null cell
    have hnull : ∀ᵐ a ∂μ, ∀ i, μ (A i) = 0 → a ∉ A i := by
      refine ae_all_iff.2 fun i ↦ ?_
      by_cases h : μ (A i) = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with a ha _ using ha
      · exact .of_forall fun a h' ↦ absurd h' h
    filter_upwards [hnull] with a ha
    by_cases hk : ∃ k, a ∈ A k
    · obtain ⟨k, hk⟩ := hk
      rw [Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ k) hk]
      exact le_iSup₂ (f := fun i (_ : μ (A i) ≠ 0) ↦ c i) k fun h ↦ ha k h hk
    · simp only [not_exists] at hk
      simp [hk]
  · calc c i = essSup ((A i).indicator fun _ ↦ c i) μ := by
          simpa [eLpNormEssSup_eq_essSup_eNorm] using
            (eLpNormEssSup_indicator_const_eq (μ := μ) (A i) (c i) hi).symm
      _ ≤ _ := essSup_mono_ae (.of_forall fun a ↦
          Finset.single_le_sum (f := fun j ↦ (A j).indicator (fun _ ↦ c j) a)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i))

/-- **Mixed seminorms of cell functions.** For pairwise disjoint measurable sets `A i` and values
`y i t` depending on a second variable, the `Lᵖ(ν)` seminorm in `t` of the `Lᵖ(μ)` seminorm of the
cell function `∑ i, 𝟙_{A i} y i t` is the `Lᵖ(μ)` seminorm of the cell function of the `Lᵖ(ν)`
seminorms of the `y i`, for every exponent `p`. -/
theorem eLpNorm_eLpNorm_sum_indicator {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    {y : ι → β → ℝ≥0∞} (hy : ∀ i, AEMeasurable (y i) ν) (p : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ y i t) a) p μ) p ν =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ eLpNorm (y i) p ν) a) p μ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · have h0 (t : β) : eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ y i t) a) 0 μ = 0 :=
      eLpNorm_exponent_zero (measurable_sum_indicator_const hA _).aestronglyMeasurable
    simp only [h0, eLpNorm_exponent_zero (measurable_sum_indicator_const hA _).aestronglyMeasurable]
    simp
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [eLpNorm_top_sum_indicator_const hA hd]
    have hm : AEMeasurable (fun t ↦ ⨆ (i) (_ : μ (A i) ≠ 0), y i t) ν :=
      AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun _ ↦ hy i
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    simp_rw [eNorm_eq_self]
    refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun i hi ↦ ?_)
    · filter_upwards [ae_all_iff.2 fun i ↦ ae_le_eLpNormEssSup (f := y i) (μ := ν)] with t ht
      refine iSup₂_mono fun i _ ↦ ?_
      simpa [eLpNorm_exponent_top (hy i).aestronglyMeasurable] using ht i
    · rw [eLpNorm_exponent_top (hy i).aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
      simp_rw [eNorm_eq_self]
      exact essSup_mono_ae (.of_forall fun t ↦
        le_iSup₂ (f := fun j (_ : μ (A j) ≠ 0) ↦ y j t) i hi)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  simp only [eLpNorm_sum_indicator_const hp₀ hp hA hd]
  have hm : AEMeasurable (fun t ↦ ∑ i, μ (A i) * y i t ^ p.toReal) ν :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hy i).pow_const _).const_mul _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hm.pow_const _).aestronglyMeasurable,
    one_div]
  congr 1
  simp_rw [eNorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
  rw [lintegral_finsetSum' _ fun i _ ↦ ((hy i).pow_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul'' _ ((hy i).pow_const _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hy i).aestronglyMeasurable, one_div,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
  simp_rw [eNorm_eq_self]

/-- The extended norm of a sum of indicator classes of pairwise disjoint sets of finite measure is
the `Lᵖ` seminorm of the function equal to `‖c i‖ₑ` on `A i` and to `0` off their union. -/
theorem eNorm_sum_indicatorConstLp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → E) :
    ‖∑ i, indicatorConstLp p (hA i) (hμA i) (c i)‖ₑ =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ ‖c i‖ₑ) a) p μ := by
  have hae : ⇑(∑ i, indicatorConstLp p (hA i) (hμA i) (c i)) =ᵐ[μ]
      fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i ↦ indicatorConstLp p (hA i) (hμA i) (c i),
      ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := p) (hs := hA i) (hμs := hμA i)
        (c := c i)] with a h₁ h₂
    simp only [h₁, h₂]
  have hm : AEStronglyMeasurable (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ c i) a) μ :=
    (Lp.aestronglyMeasurable _).congr hae
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae, ← eLpNorm_eNorm _ hm]
  simp_rw [comp_sum_indicator hd c (φ := fun x ↦ ‖x‖ₑ) eNorm_zero]

/-- **Mixed seminorms of `Lᵖ`-valued cell functions.** For pairwise disjoint sets `A i` of finite
measure, a weight `w` and values `y i t` depending on a second variable, the `Lᵖ(ν)` seminorm in
`t` of `w t ‖∑ i, 𝟙_{A i} y i t‖_{Lᵖ(μ)}` is the `Lᵖ(μ)` seminorm of the cell function of the
`Lᵖ(ν)` seminorms of `t ↦ w t ‖y i t‖`. -/
theorem eLpNorm_mul_eNorm_sum_indicatorConstLp {β E : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {w : β → ℝ≥0∞} (hw : AEMeasurable w ν)
    {y : ι → β → E} (hy : ∀ i, AEStronglyMeasurable (y i) ν) :
    eLpNorm (fun t ↦ w t * ‖∑ i, indicatorConstLp p (hA i) (hμA i) (y i t)‖ₑ) p ν =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ eLpNorm (fun t ↦ w t * ‖y i t‖ₑ) p ν) a)
        p μ := by
  have h (t : β) : w t * ‖∑ i, indicatorConstLp p (hA i) (hμA i) (y i t)‖ₑ =
      eLpNorm (fun a ↦ ∑ i, (A i).indicator (fun _ ↦ w t * ‖y i t‖ₑ) a) p μ := by
    rw [eNorm_sum_indicatorConstLp hA hμA hd,
      ← eLpNorm_const_mul_ennreal (measurable_sum_indicator_const hA _).aestronglyMeasurable]
    congr 1 with a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : a ∈ A i <;> simp [ha]
  simp_rw [h]
  exact eLpNorm_eLpNorm_sum_indicator hA hd (fun i ↦ hw.mul (hy i).eNorm) p

end TauCeti
