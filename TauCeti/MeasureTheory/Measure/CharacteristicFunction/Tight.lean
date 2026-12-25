/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity

/-!
# Characteristic functions near the origin and tightness

A set of probability measures on a finite-dimensional real inner product space is tight iff the
characteristic functions of its members are close to `1` near the origin, uniformly over the set
(`TauCeti.isTightMeasureSet_iff_forall_norm_one_sub_charFun_le`). No limit of the characteristic
functions is involved, unlike in Lévy's continuity theorem.

## Main results

* `MeasureTheory.IsTightMeasureSet.exists_forall_norm_one_sub_charFun_le`: the characteristic
  functions of a tight set of probability measures on any real inner product space are uniformly
  close to `1` near the origin.
* `TauCeti.isTightMeasureSet_iff_forall_norm_one_sub_charFun_le`: the equivalence, in finite
  dimension.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Chapter 6
  (tightness and equicontinuity of characteristic functions at the origin).
-/

public section

open MeasureTheory Filter Set TauCeti
open scoped RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

namespace MeasureTheory

/-- **Tight sets have characteristic functions uniformly close to `1` near the origin.** For a tight
set `S` of probability measures on a real inner product space and `η > 0`, there is `r > 0` such
that `‖1 - charFun μ t‖ ≤ η` for all `μ ∈ S` and `‖t‖ ≤ r`. -/
theorem IsTightMeasureSet.exists_forall_norm_one_sub_charFun_le {S : Set (Measure E)}
    (hS : IsTightMeasureSet S) (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ μ ∈ S, ∀ t : E, ‖t‖ ≤ r → ‖1 - charFun μ t‖ ≤ η := by
  obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hS
    (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨η / (2 * R), by positivity, fun μ hμ t ht ↦ ?_⟩
  have := hprob μ hμ
  have hsub : {x : E | R < ‖x‖} ⊆ Kᶜ := fun x hx hxK ↦ (hKR x hxK).not_gt hx
  have htail : μ.real {x | R < ‖x‖} ≤ η / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans (hKS μ hμ))
  have hRt : R * ‖t‖ ≤ η / 2 := by
    calc R * ‖t‖ ≤ R * (η / (2 * R)) := by gcongr
      _ = η / 2 := by field_simp
  have h := μ.norm_charFun_sub_charFun_le hR.le 0 t
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, zero_sub, norm_neg, mul_one] at h
  linarith

end MeasureTheory

namespace TauCeti

/-- **Tightness through characteristic functions.** A set `S` of probability measures on a
finite-dimensional real inner product space is tight iff their characteristic functions are
uniformly close to `1` near the origin: for every `η > 0` there is `r > 0` such that
`‖1 - charFun μ t‖ ≤ η` for all `μ ∈ S` and `‖t‖ ≤ r`. -/
theorem isTightMeasureSet_iff_forall_norm_one_sub_charFun_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set (Measure E)} (hprob : ∀ μ ∈ S, IsProbabilityMeasure μ) :
    IsTightMeasureSet S ↔
      ∀ η > 0, ∃ r > 0, ∀ μ ∈ S, ∀ t : E, ‖t‖ ≤ r → ‖1 - charFun μ t‖ ≤ η := by
  refine ⟨fun hS η hη ↦ hS.exists_forall_norm_one_sub_charFun_le hprob hη, fun h ↦
    isTightMeasureSet_of_inner_tendsto ℝ fun y ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_⟩
  obtain ⟨η', -, hη'0, hη'η⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hη'0 : 0 < η' := ENNReal.ofReal_pos.1 hη'0
  obtain ⟨r, hr, hrS⟩ := h (η' / 2) (by positivity)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * ‖y‖ / r)] with R hR hRy
  refine iSup₂_le fun μ hμ ↦ le_trans ?_ hη'η.le
  have := hprob μ hμ
  -- the frequencies `s y`, `|s| ≤ 2 / R`, lie in the ball of radius `r`
  have hnorm : ∀ s ∈ uIoc (-2 * R⁻¹) (2 * R⁻¹), ‖1 - charFun μ (s • y)‖ ≤ η' / 2 := by
    intro s hs
    have hs' : |s| ≤ 2 * R⁻¹ := by
      rw [uIoc_of_le (by linarith [inv_pos.2 hR])] at hs
      exact abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    refine hrS μ hμ _ ?_
    rw [div_le_iff₀ hr] at hRy
    calc ‖s • y‖ ≤ 2 * R⁻¹ * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
      _ = 2 * ‖y‖ / R := by ring
      _ ≤ r := (div_le_iff₀ hR).2 (by linarith)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_abs_inner_gt_le_integral_charFun hR).trans ?_)
  calc 2⁻¹ * R * ‖∫ s in -2 * R⁻¹..2 * R⁻¹, 1 - charFun μ (s • y)‖
      ≤ 2⁻¹ * R * (η' / 2 * |2 * R⁻¹ - -2 * R⁻¹|) := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = η' := by
        rw [abs_of_nonneg (by linarith [inv_pos.2 hR])]
        field_simp
        ring

end TauCeti
