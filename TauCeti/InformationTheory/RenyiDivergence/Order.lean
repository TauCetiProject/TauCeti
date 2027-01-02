/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Continuity
import TauCeti.InformationTheory.Hellinger.Order
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.LogLikelihoodRatio
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Continuity and concavity of the Rényi divergence in the order

For a finite measure `P ≠ 0` and any measure `Q`, the Rényi divergence `D_α(P ‖ Q)` is a
continuous function of the order `α ∈ [0, 1]`, with values in `[0, ∞]`. For `b > 1`, it is
continuous on `[0, b]` if `D_b(P ‖ Q)` is finite. On `(0, 1)` it is continuous for all measures.

The function `α ↦ (1 - α) D_α(P ‖ Q)` is concave on the set of positive orders at which the
divergence is finite, and differentiable in the interior of this set. Here `D_α(P ‖ Q)` is converted
to a real number, with `∞` sent to `0`. The function is `-log (H α)`, where `H α` is the Hellinger
integral (`TauCeti.one_sub_mul_toReal_renyiDiv`). If `P` and `Q` are not mutually singular, its
supremum over `(0, 1)` is the Chernoff information of `P` and `Q`. If they are mutually singular the
divergence is infinite on `(0, 1)`, so the real-valued function is `0` there while the Chernoff
information is `∞`.

## Main results

* `TauCeti.continuousOn_renyiDiv`: continuity on the set of positive orders other than `1` at which
  the divergence is finite.
* `TauCeti.continuousOn_renyiDiv_Ioo`: continuity on `(0, 1)`, finite or not.
* `TauCeti.continuousOn_renyiDiv_Icc`: continuity on `[0, b]`, through the orders `0` and `1`.
* `TauCeti.concaveOn_one_sub_mul_toReal_renyiDiv`: concavity of `(1 - α) D_α(P ‖ Q)`.
* `TauCeti.hasDerivAt_one_sub_mul_toReal_renyiDiv`: its derivative.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459v2, Theorem 7 (continuity in the order) and
  Corollary 2 (concavity of `(1 - α) D_α`).
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- The Rényi divergence is a continuous function of the order on the set of positive orders other
than `1` at which it is finite. -/
theorem continuousOn_renyiDiv :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) {α : ℝ | 0 < α ∧ α ≠ 1 ∧ renyiDiv α P Q ≠ ∞} := by
  set P' := (P univ)⁻¹ • P with hP'
  set Q' := (Q univ)⁻¹ • Q with hQ'
  have heq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) := renyiDiv_def_of_ne hα₀.ne' hα₁ P Q
  -- At these orders, the Hellinger integral of the normalized measures is neither `0` nor `∞`.
  have hfin : ∀ α ∈ {α : ℝ | 0 < α ∧ α ≠ 1 ∧ renyiDiv α P Q ≠ ∞},
      hellingerIntegral α P' Q' ≠ 0 ∧ hellingerIntegral α P' Q' ≠ ∞ := by
    rintro α ⟨hα₀, hα₁, h⟩
    exact not_or.mp fun h' ↦
      h ((renyiDiv_eq_top_iff_hellingerIntegral_inv_measure_univ_smul hα₀.ne' hα₁).mpr h')
  have hH : ContinuousOn (fun α : ℝ ↦ (hellingerIntegral α P' Q').toReal)
      {α : ℝ | 0 < α ∧ α ≠ 1 ∧ renyiDiv α P Q ≠ ∞} :=
    ENNReal.continuousOn_toReal.comp
      (continuousOn_hellingerIntegral.mono fun α hα ↦
        ⟨.inl hα.1.ne', .inl hα.2.1, (hfin α hα).2⟩)
      fun α hα ↦ (hfin α hα).2
  refine (ENNReal.continuous_ofReal.comp_continuousOn ((hH.log fun α hα ↦ ?_).div
    (continuousOn_id.sub continuousOn_const) fun α hα ↦ sub_ne_zero.mpr hα.2.1)).congr
    fun α hα ↦ ?_
  · exact (ENNReal.toReal_pos (hfin α hα).1 (hfin α hα).2).ne'
  · rw [heq hα.1 hα.2.1, ← hP', ← hQ', ite_eq_right (not_or.mpr (hfin α hα))]
    rfl

/-- The Rényi divergence is a continuous function of the order on `(0, 1)`. If the normalizations
of the measures are mutually singular, it is constant equal to `∞` there. -/
theorem continuousOn_renyiDiv_Ioo : ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioo 0 1) := by
  refine ContinuousOn.congr (f := fun α ↦ renyiDiv α ((P univ)⁻¹ • P) ((Q univ)⁻¹ • Q)) ?_
    fun α hα ↦ (renyiDiv_inv_measure_univ_smul_of_ne_zero hα.1.ne' P Q).symm
  by_cases hPQ : (P univ)⁻¹ • P ⟂ₘ (Q univ)⁻¹ • Q
  · exact continuousOn_const.congr fun α hα ↦
      (renyiDiv_eq_top_iff_mutuallySingular hα.1.le hα.2).mpr hPQ
  · exact continuousOn_renyiDiv.mono fun α hα ↦
      ⟨hα.1, hα.2.ne, (renyiDiv_eq_top_iff_mutuallySingular hα.1.le hα.2).not.mpr hPQ⟩

/-- Continuity on `[0, b]` for probability measures, from which `continuousOn_renyiDiv_Icc` follows
by normalization. -/
private theorem continuousOn_renyiDiv_Icc_of_isProbabilityMeasure [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {b : ℝ} (hb : 1 < b → renyiDiv b P Q ≠ ∞) :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Icc 0 b) := by
  intro α hα
  rcases hα.1.eq_or_lt with rfl | hα₀
  · exact (continuousWithinAt_Ioi_iff_Ici.mp (P.tendsto_renyiDiv_nhdsGT_zero Q)).mono
      Icc_subset_Ici_self
  -- A positive order has the same neighbourhoods in `(0, b]` as in `[0, b]`.
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Ioc 0 b) ?_ ?_
  swap
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hα₀)] with β hβ hβ₀
      using ⟨hβ₀, hβ.2⟩
  rcases lt_trichotomy α 1 with hα₁ | rfl | hα₁
  · exact (continuousOn_renyiDiv_Ioo.continuousAt (Ioo_mem_nhds hα₀ hα₁)).continuousWithinAt
  · refine continuousWithinAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    -- The left limit at one always exists; the right limit is used only if `1 < b`.
    · exact (P.tendsto_renyiDiv_nhdsLT_one Q).mono_left (nhdsWithin_mono _ inter_subset_right)
    rcases hα.2.eq_or_lt with rfl | hb₁
    · simp [ContinuousWithinAt, Ioc_inter_Ioi]
    · exact (P.tendsto_renyiDiv_nhdsGT_one Q (.inr ⟨b, hb₁, hb hb₁⟩)).mono_left
        (nhdsWithin_mono _ inter_subset_right)
  · have hb₁ : 1 < b := hα₁.trans_le hα.2
    have hcont : ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioc 1 b) :=
      continuousOn_renyiDiv.mono fun β (hβ : β ∈ Ioc 1 b) ↦
        ⟨zero_lt_one.trans hβ.1, hβ.1.ne', ne_top_of_le_ne_top (hb hb₁)
          (renyiDiv_le_renyiDiv_of_le (zero_lt_one.trans hβ.1).le hβ.2)⟩
    refine (hcont α ⟨hα₁, hα.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hα₁)] with β hβ hβ₁
      using ⟨hβ₁, hβ.2⟩

/-- **Continuity of the Rényi divergence in the order.** For a finite measure `P ≠ 0` and any
measure `Q`, the function `α ↦ D_α(P ‖ Q)` is continuous on `[0, b]` if `b ≤ 1` or `D_b(P ‖ Q)` is
finite. -/
theorem continuousOn_renyiDiv_Icc [IsFiniteMeasure P] [NeZero P] {b : ℝ}
    (hb : 1 < b → renyiDiv b P Q ≠ ∞) :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Icc 0 b) := by
  -- For an infinite or zero measure `Q` the divergence is `∞` at all these orders.
  by_cases hQtop : Q univ = ∞
  · simp only [renyiDiv_eq_top_of_measure_univ_eq_top _ P hQtop]
    exact continuousOn_const
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simp only [renyiDiv_zero_measure_right]
    exact continuousOn_const
  simp only [← renyiDiv_inv_measure_univ_smul _ P Q] at hb ⊢
  exact continuousOn_renyiDiv_Icc_of_isProbabilityMeasure hb

/-- For a finite measure `P ≠ 0` and any measure `Q`, the function `α ↦ D_α(P ‖ Q)` is continuous on
`(0, b]` if `b ≤ 1` or `D_b(P ‖ Q)` is finite. The case `b = 1` is
`TauCeti.continuousOn_renyiDiv_Ioc_one`. -/
theorem continuousOn_renyiDiv_Ioc [IsFiniteMeasure P] [NeZero P] {b : ℝ}
    (hb : 1 < b → renyiDiv b P Q ≠ ∞) :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioc 0 b) :=
  (continuousOn_renyiDiv_Icc hb).mono Ioc_subset_Icc_self

/-- For a finite measure `P ≠ 0` and any measure `Q`, the function `α ↦ D_α(P ‖ Q)` is continuous on
`(0, 1]`, with values in `[0, ∞]`. -/
theorem continuousOn_renyiDiv_Ioc_one [IsFiniteMeasure P] [NeZero P] :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioc 0 1) :=
  continuousOn_renyiDiv_Ioc (by simp)

/-- For probability measures, a finite Rényi divergence of positive order forces the Hellinger
integral of that order to be neither `0` nor `∞`. -/
private lemma hellingerIntegral_ne_zero_ne_top_of_renyiDiv_ne_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα₀ : 0 < α) (h : renyiDiv α P Q ≠ ∞) :
    hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  · exact (renyiDiv_ne_top_iff hα₀.ne' hα₁).mp h

/-- For probability measures `P` and `Q`, the function `α ↦ (1 - α) D_α(P ‖ Q)` is concave on the
set of positive orders at which the divergence is finite. -/
theorem concaveOn_one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConcaveOn ℝ {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞}
      fun α ↦ (1 - α) * (renyiDiv α P Q).toReal := by
  -- The divergence increases with the order, so this set is an interval.
  have hS : Convex ℝ {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞} :=
    convex_iff_ordConnected.mpr ⟨fun x hx y hy z hz ↦ ⟨hx.1.trans_le hz.1,
      ne_top_of_le_ne_top hy.2 (renyiDiv_le_renyiDiv_of_le (hx.1.trans_le hz.1).le hz.2)⟩⟩
  by_cases hPQ : P ⟂ₘ Q
  · -- The divergence is infinite at all positive orders.
    have hempty : {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞} = ∅ :=
      eq_empty_of_forall_notMem fun α hα ↦
        hα.2 (renyiDiv_eq_top_of_mutuallySingular α hPQ)
    rw [hempty]
    exact ⟨convex_empty, by simp⟩
  have hsub : {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞} ⊆ {α : ℝ | hellingerIntegral α P Q ≠ ∞} :=
    fun α hα ↦ (hellingerIntegral_ne_zero_ne_top_of_renyiDiv_ne_top hα.1 hα.2).2
  exact ((convexOn_log_toReal_hellingerIntegral hPQ).subset hsub hS).neg.congr
    fun α hα ↦ (one_sub_mul_toReal_renyiDiv hα.1).symm

/-- For probability measures `P` and `Q`, in the interior of the set of positive orders at which the
divergence is finite, the function `α ↦ (1 - α) D_α(P ‖ Q)` has derivative
`-(∫ (dP/dQ) ^ α log (dP/dQ) dQ) / H α`, where `H α` is the Hellinger integral. -/
theorem hasDerivAt_one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (h : α ∈ interior {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞}) :
    HasDerivAt (fun β ↦ (1 - β) * (renyiDiv β P Q).toReal)
      (-((∫ x, (P.rnDeriv Q x).toReal ^ α * llr P Q x ∂Q) / (hellingerIntegral α P Q).toReal))
      α := by
  have hH : ∀ β ∈ {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞},
      hellingerIntegral β P Q ≠ 0 ∧ hellingerIntegral β P Q ≠ ∞ :=
    fun β hβ ↦ hellingerIntegral_ne_zero_ne_top_of_renyiDiv_ne_top hβ.1 hβ.2
  obtain ⟨h₀, htop⟩ := hH α (interior_subset h)
  have hsub : {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞} ⊆ {β : ℝ | hellingerIntegral β P Q ≠ ∞} :=
    fun β hβ ↦ (hH β hβ).2
  have hderiv := hasDerivAt_toReal_hellingerIntegral (interior_mono hsub h)
  refine (hderiv.log (ENNReal.toReal_pos h₀ htop).ne').neg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds h] with β hβ
  exact one_sub_mul_toReal_renyiDiv (interior_subset hβ).1

/-- For finite measures that are not mutually singular, the orders in `(0, 1)` are in the interior
of the set of positive orders at which the Rényi divergence is finite. -/
theorem Ioo_subset_interior_renyiDiv_ne_top [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : ¬P ⟂ₘ Q) : Ioo (0 : ℝ) 1 ⊆ interior {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞} :=
  interior_maximal (fun _ hβ ↦
    ⟨hβ.1, (renyiDiv_eq_top_iff_mutuallySingular hβ.1.le hβ.2).not.mpr hPQ⟩) isOpen_Ioo

end TauCeti
