/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Order
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.LogLikelihoodRatio
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Continuity and concavity of the Rényi divergence in the order

For probability measures `P` and `Q`, the Rényi divergence `D_α(P ‖ Q)`, completed at the order `1`
by the Kullback–Leibler divergence, is a continuous function of the order `α ∈ (0, 1]`, with values
in `[0, ∞]`. It is continuous on `(0, b]` if `D_b(P ‖ Q)` is finite.

The function `α ↦ (1 - α) D_α(P ‖ Q)` is concave on the set of positive orders at which the
divergence is finite, and differentiable in the interior of this set. It is `-log (H α)`, where
`H α` is the Hellinger integral, and its supremum over `(0, 1)` is the Chernoff information of `P`
and `Q`.

## Main results

* `TauCeti.continuousOn_renyiDiv`: continuity on the set of positive orders other than `1` at which
  the divergence is finite.
* `TauCeti.continuousOn_renyiDiv_Ioo`: continuity on `(0, 1)`, finite or not.
* `TauCeti.continuousOn_update_renyiDiv_Ioc`: continuity on `(0, b]`, through the order `1`.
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

/-- The Rényi divergence of σ-finite measures is a continuous function of the order on the set of
positive orders other than `1` at which it is finite. -/
theorem continuousOn_renyiDiv [SigmaFinite P] [SigmaFinite Q] :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) {α : ℝ | 0 < α ∧ α ≠ 1 ∧ renyiDiv α P Q ≠ ∞} := by
  have hH : ContinuousOn (fun α : ℝ ↦ (hellingerIntegral α P Q).toReal)
      {α : ℝ | 0 < α ∧ α ≠ 1 ∧ renyiDiv α P Q ≠ ∞} :=
    ENNReal.continuousOn_toReal.comp
      (continuousOn_hellingerIntegral.mono fun α hα ↦
        ⟨hα.1, .inl hα.2.1, (renyiDiv_ne_top_iff.mp hα.2.2).2⟩)
      fun α hα ↦ (renyiDiv_ne_top_iff.mp hα.2.2).2
  refine (ENNReal.continuous_ofReal.comp_continuousOn ((hH.log fun α hα ↦ ?_).div
    (continuousOn_id.sub continuousOn_const) fun α hα ↦ sub_ne_zero.mpr hα.2.1)).congr
    fun α hα ↦ ?_
  · obtain ⟨h₀, htop⟩ := renyiDiv_ne_top_iff.mp hα.2.2
    exact (ENNReal.toReal_pos h₀ htop).ne'
  · obtain ⟨h₀, htop⟩ := renyiDiv_ne_top_iff.mp hα.2.2
    exact renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h₀ htop

/-- The Rényi divergence of finite measures is a continuous function of the order on `(0, 1)`. If
the measures are mutually singular, it is constant equal to `∞` there. -/
theorem continuousOn_renyiDiv_Ioo [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioo 0 1) := by
  by_cases hPQ : P ⟂ₘ Q
  · exact continuousOn_const.congr fun α hα ↦
      (renyiDiv_eq_top_iff_mutuallySingular hα.1 hα.2).mpr hPQ
  · exact continuousOn_renyiDiv.mono fun α hα ↦
      ⟨hα.1, hα.2.ne, (renyiDiv_eq_top_iff_mutuallySingular hα.1 hα.2).not.mpr hPQ⟩

/-- **Continuity of the Rényi divergence in the order.** For probability measures `P` and `Q`, if
`D_b(P ‖ Q)` is finite then `α ↦ D_α(P ‖ Q)` is continuous on `(0, b]`, where the value at the order
`1` is the Kullback–Leibler divergence. The value has to be set because `renyiDiv 1 P Q` is `0`; for
this reason too the hypothesis is satisfied by `b = 1`, and the function is continuous on `(0, 1]`
for all probability measures (`TauCeti.continuousOn_update_renyiDiv_Ioc_one`). -/
theorem continuousOn_update_renyiDiv_Ioc [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {b : ℝ}
    (hb : renyiDiv b P Q ≠ ∞) :
    ContinuousOn (Function.update (fun α : ℝ ↦ renyiDiv α P Q) 1 (klDiv P Q)) (Ioc 0 b) := by
  intro α hα
  rcases lt_trichotomy α 1 with hα₁ | rfl | hα₁
  · exact ((continuousWithinAt_update_of_ne hα₁.ne).mpr
      (continuousOn_renyiDiv_Ioo.continuousAt (Ioo_mem_nhds hα.1 hα₁)).continuousWithinAt)
  · rw [continuousWithinAt_update_same]
    -- The left limit at one always exists; the right limit is used only if `1 < b`.
    have hsub : Ioc 0 b \ {1} ⊆ Iio 1 ∪ Ioc 1 b := fun β hβ ↦
      (lt_or_gt_of_ne hβ.2).imp id fun h ↦ ⟨h, hβ.1.2⟩
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsub)
    rw [nhdsWithin_union]
    refine tendsto_renyiDiv_nhdsLT_one.sup ?_
    rcases hα.2.eq_or_lt with rfl | hb₁
    · simp
    · exact (tendsto_renyiDiv_nhdsGT_one P Q (.inr ⟨b, hb₁, hb⟩)).mono_left
        (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · have hb₁ : 1 < b := hα₁.trans_le hα.2
    refine (continuousWithinAt_update_of_ne hα₁.ne').mpr ?_
    have hcont : ContinuousOn (fun α : ℝ ↦ renyiDiv α P Q) (Ioc 1 b) :=
      continuousOn_renyiDiv.mono fun β (hβ : β ∈ Ioc 1 b) ↦
        ⟨zero_lt_one.trans hβ.1, hβ.1.ne', ne_top_of_le_ne_top hb
          (renyiDiv_le_renyiDiv_of_le (zero_lt_one.trans hβ.1).le hb₁.ne' hβ.2)⟩
    refine (hcont α ⟨hα₁, hα.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hα₁)] with β hβ hβ₁
      using ⟨hβ₁, hβ.2⟩

/-- For all probability measures `P` and `Q`, the function equal to `D_α(P ‖ Q)` for `α < 1` and to
the Kullback–Leibler divergence at `α = 1` is continuous on `(0, 1]`, with values in `[0, ∞]`. -/
theorem continuousOn_update_renyiDiv_Ioc_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ContinuousOn (Function.update (fun α : ℝ ↦ renyiDiv α P Q) 1 (klDiv P Q)) (Ioc 0 1) :=
  continuousOn_update_renyiDiv_Ioc (by simp)

/-- For probability measures and a nonnegative order, `(1 - α) D_α(P ‖ Q)` is `-log (H α)`, where
`H α` is the Hellinger integral. -/
theorem one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ}
    (hα : 0 ≤ α) :
    (1 - α) * (renyiDiv α P Q).toReal = -Real.log (hellingerIntegral α P Q).toReal := by
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp
  rw [toReal_renyiDiv hα]
  field_simp [sub_ne_zero.mpr hα₁]
  ring

/-- For probability measures `P` and `Q`, the function `α ↦ (1 - α) D_α(P ‖ Q)` is concave on the
set of positive orders at which the divergence is finite. -/
theorem concaveOn_one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConcaveOn ℝ {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞}
      fun α ↦ (1 - α) * (renyiDiv α P Q).toReal := by
  by_cases hPQ : P ⟂ₘ Q
  · -- The divergence is infinite at all positive orders other than `1`.
    have hsub : {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞} = {1} := by
      ext α
      refine ⟨fun hα ↦ by_contra fun h ↦ hα.2 (renyiDiv_eq_top_of_mutuallySingular hα.1 h hPQ), ?_⟩
      rintro rfl
      simp
    rw [hsub]
    exact ⟨convex_singleton _, by rintro _ rfl _ rfl s t - - hst; simp [hst]⟩
  have hset : {α : ℝ | 0 < α ∧ renyiDiv α P Q ≠ ∞} =
      Ioi 0 ∩ {α : ℝ | hellingerIntegral α P Q ≠ ∞} := by
    ext α
    simp [hellingerIntegral_ne_zero_of_not_mutuallySingular hPQ α]
  have hconv := convexOn_log_toReal_hellingerIntegral hPQ
  rw [hset]
  exact (hconv.subset inter_subset_right ((convex_Ioi 0).inter hconv.1)).neg.congr
    fun α hα ↦ (one_sub_mul_toReal_renyiDiv (mem_Ioi.mp hα.1).le).symm

/-- In the interior of the set of positive orders at which the divergence is finite, the function
`α ↦ (1 - α) D_α(P ‖ Q)` has derivative `-(∫ (dP/dQ) ^ α log (dP/dQ) dQ) / H α`, where `H α` is the
Hellinger integral. -/
theorem hasDerivAt_one_sub_mul_toReal_renyiDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (h : α ∈ interior {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞}) :
    HasDerivAt (fun β ↦ (1 - β) * (renyiDiv β P Q).toReal)
      (-((∫ x, (P.rnDeriv Q x).toReal ^ α * llr P Q x ∂Q) / (hellingerIntegral α P Q).toReal))
      α := by
  obtain ⟨h₀, htop⟩ := renyiDiv_ne_top_iff.mp (interior_subset h).2
  have hsub : {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞} ⊆ {β : ℝ | hellingerIntegral β P Q ≠ ∞} :=
    fun _ hβ ↦ (renyiDiv_ne_top_iff.mp hβ.2).2
  have hderiv := hasDerivAt_toReal_hellingerIntegral (interior_mono hsub h)
  refine (hderiv.log (ENNReal.toReal_pos h₀ htop).ne').neg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds h] with β hβ
  exact one_sub_mul_toReal_renyiDiv (interior_subset hβ).1.le

/-- For finite measures that are not mutually singular, the orders in `(0, 1)` are in the interior
of the set of positive orders at which the Rényi divergence is finite. -/
theorem Ioo_subset_interior_renyiDiv_ne_top [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hPQ : ¬P ⟂ₘ Q) : Ioo (0 : ℝ) 1 ⊆ interior {β : ℝ | 0 < β ∧ renyiDiv β P Q ≠ ∞} :=
  interior_maximal (fun _ hβ ↦
    ⟨hβ.1, (renyiDiv_eq_top_iff_mutuallySingular hβ.1 hβ.2).not.mpr hPQ⟩) isOpen_Ioo

end TauCeti
