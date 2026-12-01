/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic

/-!
# Arbitrary-filter Portmanteau criteria

Mathlib's open-set, closed-set, and bounded-Lipschitz portmanteau theorems for
`MeasureTheory.ProbabilityMeasure` require `Filter.IsCountablyGenerated` on the index filter.
This file removes the countable-generation assumption via finite Riemann-sum approximations of
nonnegative bounded continuous functions, yielding arbitrary-filter versions of `(O) ⇒ (T)`,
`(C) ⇒ (T)`, and `(T) ⇔ (Lip)`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isOpen_le_liminf_of_filter` — open-set
  portmanteau implication `(O) ⇒ (T)` along an arbitrary filter, without countable generation.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isClosed_limsup_le_of_filter` — closed-set
  portmanteau implication `(C) ⇒ (T)` along an arbitrary filter, without countable generation.
* `MeasureTheory.ProbabilityMeasure.limsup_measureReal_le_of_forall_lipschitz_integral_tendsto` —
  convergence of bounded Lipschitz integrals along an arbitrary filter implies the closed-set
  `limsup` bound `limsup (μs ·).real s ≤ μ.real s`.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lipschitz_integral_tendsto_of_filter` —
  bounded Lipschitz portmanteau characterization `(T) ⇔ (Lip)` along an arbitrary filter, without
  countable generation.

## Source

* `MeasureTheory.ProbabilityMeasure.limsup_measureReal_le_of_forall_lipschitz_integral_tendsto` is
  adapted from the thickened-indicator closed-set `limsup` bound in the reverse direction of
  Mathlib's `MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`
  (`Mathlib/MeasureTheory/Measure/Portmanteau.lean`).
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_lipschitz_integral_tendsto_of_filter`
  retains Mathlib's derivation of those closed-set `limsup` bounds (via
  `MeasureTheory.ProbabilityMeasure.limsup_measureReal_le_of_forall_lipschitz_integral_tendsto`),
  and replaces only the step from closed-set bounds to weak convergence—which in Mathlib requires
  `Filter.IsCountablyGenerated`—with
  `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isClosed_limsup_le_of_filter`.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Theorem 2.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- **Portmanteau `(O) ⇒ (T)` for an arbitrary filter.** If `μ U ≤ liminf (μs · U)` along an
arbitrary filter `L` for every open set `U`, then `μs` converges weakly to `μ`. Unlike Mathlib's
`MeasureTheory.tendsto_of_forall_isOpen_le_liminf`, no countable-generation assumption on `L` is
required. -/
theorem tendsto_of_forall_isOpen_le_liminf_of_filter
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hopen : ∀ U : Set X, IsOpen U → μ U ≤ L.liminf (fun i ↦ μs i U)) :
    Tendsto μs L (𝓝 μ) := by
  rcases L.eq_or_neBot with rfl | _
  · simp
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_
  refine BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
    fun f hf ↦ ?_
  have hbd_above : IsBoundedUnder (· ≤ ·) L (fun i ↦ ∫ x, f x ∂(μs i : Measure X)) :=
    BddAbove.isBoundedUnder L.univ_mem <| by
      simpa using (BoundedContinuousFunction.isBounded_range_integral
        (fun i ↦ (μs i : Measure X)) f).bddAbove
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M : ℝ := ‖f‖ + 1 with hM_def
  have hM : 0 < M := by rw [hM_def]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M / ε)
  set k : ℕ := m + 1 with hk_def
  have hk_pos : (0 : ℝ) < k := by rw [hk_def]; positivity
  set a : ℝ := M / k with ha_def
  have ha : 0 < a := by rw [ha_def]; positivity
  have ha_lt : a < ε / 2 := by
    rw [ha_def, div_lt_iff₀ hk_pos]
    have hmk : (m : ℝ) < k := by
      rw [hk_def]
      exact_mod_cast Nat.lt_succ_self m
    nlinarith [(div_lt_iff₀ hε).1 hm]
  have hka (x : X) : f x ≤ k * a := by
    rw [ha_def, mul_div_cancel₀ M hk_pos.ne', hM_def]
    linarith [le_trans (le_abs_self _) (f.norm_coe_le_norm x)]
  have hev : ∀ᶠ i in L, ∀ j ∈ Finset.range k,
      (μ : Measure X).real {x | (j : ℝ) * a < f x} - ε / (2 * M) <
        (μs i : Measure X).real {x | (j : ℝ) * a < f x} :=
    (Filter.eventually_all_finset (Finset.range k)).2 fun j _ ↦
      FiniteMeasure.eventually_measureReal_sub_lt_of_le_liminf
        (μ := μ.toFiniteMeasure) (μs := fun i ↦ (μs i).toFiniteMeasure)
        (hopen _ (isOpen_lt continuous_const f.continuous)) (by positivity)
  have hev_int : ∀ᶠ i in L, ∫ x, f x ∂(μ : Measure X) - ε ≤ ∫ x, f x ∂(μs i : Measure X) := by
    filter_upwards [hev] with i hi
    have hμ_le := MeasureTheory.integral_le_mul_sum_measureReal_gt (μ : Measure X)
      (f.integrable _) (ae_of_all _ fun x ↦ hf x) ha (ae_of_all _ hka)
    have hμi_ge := MeasureTheory.mul_sum_measureReal_gt_le_integral_add (μs i : Measure X)
      (f.integrable _) (ae_of_all _ fun x ↦ hf x) k ha
    rw [probReal_univ, mul_one] at hμi_ge
    have hsum : ∑ j ∈ Finset.range k,
        ((μ : Measure X).real {x | (j : ℝ) * a < f x} - ε / (2 * M)) ≤
        ∑ j ∈ Finset.range k, (μs i : Measure X).real {x | (j : ℝ) * a < f x} :=
      Finset.sum_le_sum fun j hj ↦ (hi j hj).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum ha.le
    have hcancel : a * ((k : ℝ) * (ε / (2 * M))) = ε / 2 := by rw [ha_def]; field_simp
    linarith
  linarith [Filter.le_liminf_of_le hbd_above.isCobounded_ge hev_int]

/-- **Portmanteau `(C) ⇒ (T)` for an arbitrary filter.** If `limsup (μs · F) ≤ μ F` along an
arbitrary filter `L` for every closed set `F`, then `μs` converges weakly to `μ`. Unlike Mathlib's
`MeasureTheory.tendsto_of_forall_isClosed_limsup_le`, no countable-generation assumption on `L` is
required. -/
theorem tendsto_of_forall_isClosed_limsup_le_of_filter
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hclosed : ∀ F : Set X, IsClosed F → L.limsup (fun i ↦ μs i F) ≤ μ F) :
    Tendsto μs L (𝓝 μ) := by
  rcases L.eq_or_neBot with rfl | _
  · simp
  refine tendsto_of_forall_isOpen_le_liminf_of_filter fun U hU ↦ ENNReal.coe_le_coe.1 ?_
  rw [ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofNNReal_liminf
    (isBoundedUnder_of ⟨1, fun _ ↦ apply_le_one _ _⟩).isCoboundedUnder_ge]
  simp_rw [ennreal_coeFn_eq_coeFn_toMeasure]
  refine limsup_measure_closed_le_iff_liminf_measure_open_ge.mp (fun F hF ↦ ?_) U hU
  have hle := ENNReal.coe_le_coe.2 (hclosed F hF)
  rw [ENNReal.ofNNReal_limsup (isBoundedUnder_of ⟨1, fun _ ↦ apply_le_one _ _⟩)] at hle
  simpa only [Function.comp_def, ennreal_coeFn_eq_coeFn_toMeasure] using hle

/-- If the integrals of all bounded Lipschitz functions against `μs` converge to their integrals
against `μ` along a nontrivial filter `L`, then `limsup (μs ·).real s ≤ μ.real s` for every
closed set `s`.

Adapted from the thickened-indicator closed-set `limsup` bound in Mathlib's
`MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`
(`Mathlib/MeasureTheory/Measure/Portmanteau.lean`). -/
theorem limsup_measureReal_le_of_forall_lipschitz_integral_tendsto
    {X ι : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {L : Filter ι} [NeBot L] {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ F : X → ℝ, (∃ M, ∀ x y, dist (F x) (F y) ≤ M) → (∃ K, LipschitzWith K F) →
      Tendsto (fun i ↦ ∫ x, F x ∂(μs i : Measure X)) L (𝓝 (∫ x, F x ∂(μ : Measure X))))
    {s : Set X} (hs : IsClosed s) :
    L.limsup (fun i ↦ (μs i : Measure X).real s) ≤ (μ : Measure X).real s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let fs : ℕ → BoundedContinuousFunction X ℝ≥0 := fun n ↦
    thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) s
  have key₁ : Tendsto (fun n ↦ ∫ x, (fs n x : ℝ) ∂(μ : Measure X)) atTop
      (𝓝 ((μ : Measure X).real s)) :=
    tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure X) hs
      (δs := fun n ↦ (1 : ℝ) / (n + 1)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (key₁.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε)))
  have hbd : ∃ C, ∀ x y, dist (fs M x : ℝ) (fs M y : ℝ) ≤ C := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have h1 (z : X) : (fs M z : ℝ) ≤ 1 := thickenedIndicator_le_one _ _ _
    have h2 (z : X) : 0 ≤ (fs M z : ℝ) := (fs M z).coe_nonneg
    constructor <;> linarith [h1 x, h1 y, h2 x, h2 y]⟩
  have hlip : ∃ K, LipschitzWith K (fun x ↦ (fs M x : ℝ)) :=
    ⟨_, lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (M + 1)) (by positivity) s⟩
  have ev_near : ∀ᶠ i in L,
      (μs i : Measure X).real s ≤ (∫ x, (fs M x : ℝ) ∂(μ : Measure X)) + ε / 2 := by
    refine ((h (fun x ↦ (fs M x : ℝ)) hbd hlip).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε))).mono fun i hi ↦ le_trans ?_ hi.le
    have hle := ENNReal.toReal_mono ((fs M).lintegral_lt_top_of_nnreal _).ne
      (measure_le_lintegral_thickenedIndicator (μs i : Measure X) hs.measurableSet
        (by positivity : (0 : ℝ) < 1 / (M + 1)))
    rwa [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] at hle
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_of_le L (x := 0) (by simp)) ev_near).trans
    (by linarith [hM M le_rfl])

/-- **Portmanteau `(T) ⇔ (Lip)` for an arbitrary filter.** Weak convergence of probability measures
along an arbitrary filter `L` on a pseudo-emetric space with opens-measurable structure is
equivalent to convergence of integrals of all bounded Lipschitz functions. Unlike Mathlib's
`MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto`, no countable-generation assumption
on `L` is required. -/
theorem tendsto_iff_forall_lipschitz_integral_tendsto_of_filter
    {X ι : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {L : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs L (𝓝 μ) ↔
      ∀ F : X → ℝ, (∃ M, ∀ x y, dist (F x) (F y) ≤ M) → (∃ K, LipschitzWith K F) →
        Tendsto (fun i ↦ ∫ x, F x ∂(μs i : Measure X)) L (𝓝 (∫ x, F x ∂(μ : Measure X))) := by
  constructor
  · intro h F hF_bd hF_lip
    simpa only [BoundedContinuousFunction.coe_mk] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
        ⟨⟨F, hF_lip.choose_spec.continuous⟩, hF_bd⟩
  intro h
  rcases L.eq_or_neBot with rfl | _
  · simp
  refine tendsto_of_forall_isClosed_limsup_le_of_filter fun s hs ↦ ?_
  have hle := limsup_measureReal_le_of_forall_lipschitz_integral_tendsto h hs
  simpa using hle

end MeasureTheory.ProbabilityMeasure
