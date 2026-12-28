/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Necessity of the Muckenhoupt condition `A_p`

If the uncentred maximal operator `M_u` of a measure `μ` satisfies a weighted weak or strong type
`(p, p)` inequality for `w dμ` with constant `C`, where `1 < p`, then `[w]_{A_p} ≤ C`. For the
strong type, open sets are assumed to be measurable. No doubling of `μ` and no measurability of `w`
is needed, and the inequality is only used for simple functions with values in `ℝ≥0`.

## Main results

* `MeasureTheory.Measure.muckenhouptApConst_le_of_setLAverage_rpow_mul_le`: for `1 < p`, if
  `(⨍_B g dμ)^p w(B) ≤ C ∫_B g^p w dμ` for all simple `g` and all balls `B`, then `[w]_{A_p} ≤ C`.
* `MeasureTheory.Measure.muckenhouptApConst_le_of_weakType`: for `1 < p`, a weak type `(p, p)`
  inequality for `M_u` with constant `C` gives `[w]_{A_p} ≤ C`.
* `MeasureTheory.Measure.muckenhouptApConst_le_of_strongType`: for `1 < p`, a strong type `(p, p)`
  inequality for `M_u` with constant `C` gives `[w]_{A_p} ≤ C`, if open sets are measurable.

## Proof

The classical test function is the dual weight `σ = w ^ (-(p - 1)⁻¹)` on `B`, which satisfies
`σ ^ p * w = σ` where `0 < w < ∞`. The integral of `σ` over `B` is the supremum of the integrals of
the simple functions `g ≤ σ` with values in `ℝ≥0`. These satisfy `g ^ p * w ≤ g` at every point,
also where `w` is `0` or `∞`, and have finite integral over a ball of finite measure, so the `A_p`
bound follows for each `g` by cancellation, without approximating `w`.

## References

* B. Muckenhoupt, *Weighted norm inequalities for the Hardy maximal function*, Trans. Amer.
  Math. Soc. **165** (1972), 207–226.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §7.1.
-/

public section

namespace MeasureTheory.Measure

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {p : ℝ}
  {w : X → ℝ≥0∞} {C : ℝ≥0∞}

/-- **The `A_p` condition from ball averages.** Let `1 < p`. If
`(⨍_B g dμ)^p ∫_B w dμ ≤ C ∫_B g^p w dμ` for every simple function `g : X → ℝ≥0` and every open
ball `B`, then `[w]_{A_p} ≤ C`. Neither `w` nor the balls need be measurable. -/
theorem muckenhouptApConst_le_of_setLAverage_rpow_mul_le (hp : 1 < p)
    (hball : ∀ (g : SimpleFunc X ℝ≥0) (x : X) (r : ℝ),
      (⨍⁻ z in ball x r, g z ∂μ) ^ p * ∫⁻ z in ball x r, w z ∂μ ≤
        C * ∫⁻ z in ball x r, (g z : ℝ≥0∞) ^ p * w z ∂μ) :
    μ.muckenhouptApConst p w ≤ C := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine muckenhouptApConst_le_iff.2 fun x r _ ↦ ?_
  -- Replace the integral of the dual weight by those of the simple functions `g` below it.
  rw [setLAverage_eq μ (fun z ↦ w z ^ (-(p - 1)⁻¹)), lintegral_eq_nnreal]
  simp only [ENNReal.iSup_div, ENNReal.iSup_rpow_of_pos hp1, ENNReal.mul_iSup, iSup_le_iff]
  intro g hg
  simp only [← SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_apply, ← setLAverage_eq]
  set a := ⨍⁻ z in ball x r, g z ∂μ with ha
  rcases eq_or_ne a 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos hp1]
  have hB0 : μ (ball x r) ≠ 0 := fun h ↦ h0 (by simp [ha, restrict_eq_zero.2 h])
  have hBt : μ (ball x r) ≠ ∞ := fun h ↦ h0 (by simp [ha, setLAverage_eq, h])
  have hint : μ (ball x r) * a = ∫⁻ z in ball x r, g z ∂μ := measure_mul_setLAverage _ hBt
  have htop : μ (ball x r) * a ≠ ∞ := by
    rw [hint]
    exact (setLIntegral_lt_top_of_bddAbove hBt
      (g.finite_range.subset (image_subset_range _ _)).bddAbove).ne
  have hpt (z : X) : (g z : ℝ≥0∞) ^ p * w z ≤ g z := by
    have hle : (g z : ℝ≥0∞) ^ (p - 1) ≤ (w z)⁻¹ := by
      simpa only [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hp1.ne', ENNReal.rpow_neg_one]
        using ENNReal.rpow_le_rpow (hg z) hp1.le
    rw [ENNReal.rpow_eq_mul_rpow_sub_one _ hp.le, mul_assoc]
    exact mul_le_of_le_one_right' ((mul_le_mul_left hle _).trans (ENNReal.inv_mul_le_one _))
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero hB0 h0) htop).1 ?_
  calc μ (ball x r) * a * ((⨍⁻ z in ball x r, w z ∂μ) * a ^ (p - 1))
      = a ^ p * ∫⁻ z in ball x r, w z ∂μ := by
        rw [← measure_mul_setLAverage w hBt, ENNReal.rpow_eq_mul_rpow_sub_one a hp.le]; ring
    _ ≤ C * ∫⁻ z in ball x r, (g z : ℝ≥0∞) ^ p * w z ∂μ := hball g x r
    _ ≤ C * ∫⁻ z in ball x r, g z ∂μ := by gcongr with z; exact hpt z
    _ = μ (ball x r) * a * C := by rw [hint, mul_comm]

/-- For `0 < p`, a simple function `g : X → ℝ≥0` and a ball `B`, there is a simple function `f`
with `⨍_B g ≤ M_u f` on `B` and `∫ f^p w ≤ ∫_B g^p w`. If `μ B < ∞`, it is the restriction of `g` to
a measurable hull of `B`; otherwise `⨍_B g = 0`. Neither `B` nor `w` need be measurable. -/
private theorem exists_setLAverage_le_uncenteredMaximalFunction (hp : 0 < p) (w : X → ℝ≥0∞)
    (g : SimpleFunc X ℝ≥0) (x : X) (r : ℝ) :
    ∃ f : SimpleFunc X ℝ≥0,
      (∀ y ∈ ball x r, ⨍⁻ z in ball x r, g z ∂μ ≤ uncenteredMaximalFunction μ f y) ∧
      ∫⁻ z, ‖f z‖ₑ ^ p * w z ∂μ ≤ ∫⁻ z in ball x r, (g z : ℝ≥0∞) ^ p * w z ∂μ := by
  rcases eq_or_ne (μ (ball x r)) ∞ with hB | hB
  · exact ⟨0, by simp [setLAverage_eq, hB], by simp [ENNReal.zero_rpow_of_pos hp]⟩
  have hT := measurableSet_toMeasurable μ (ball x r)
  refine ⟨g.restrict (toMeasurable μ (ball x r)), fun y hy ↦ ?_, le_of_eq ?_⟩
  · refine (laverage_congr ?_).trans_le (setLAverage_le_uncenteredMaximalFunction μ _ hy)
    rw [← restrict_toMeasurable hB]
    filter_upwards [ae_restrict_mem hT] with z hz
    simp [SimpleFunc.coe_restrict _ hT, hz]
  · rw [← restrict_toMeasurable hB, ← lintegral_indicator hT]
    congr with z
    by_cases hz : z ∈ toMeasurable μ (ball x r) <;>
      simp [SimpleFunc.coe_restrict _ hT, hz, ENNReal.zero_rpow_of_pos hp]

/-- **Necessity of `A_p` for the weak type inequality.** Let `1 < p`. If
`t^p w({M_u f > t}) ≤ C ∫ f^p w dμ` for every simple function `f : X → ℝ≥0` and every `t`, then
`[w]_{A_p} ≤ C`. Neither `w` nor the open balls need be measurable. -/
theorem muckenhouptApConst_le_of_weakType (hp : 1 < p)
    (hweak : ∀ (f : SimpleFunc X ℝ≥0) (t : ℝ≥0∞),
      t ^ p * (μ.withDensity w) {x | t < uncenteredMaximalFunction μ f x} ≤
        C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ) :
    μ.muckenhouptApConst p w ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  refine muckenhouptApConst_le_of_setLAverage_rpow_mul_le hp fun g x r ↦ ?_
  obtain ⟨f, hf, hfg⟩ := exists_setLAverage_le_uncenteredMaximalFunction hp0 w g x r
  rw [ENNReal.rpow_eq_iSup_lt _ hp0]
  simp only [ENNReal.iSup_mul, iSup_le_iff]
  refine fun t ht ↦ (mul_le_mul_right ?_ _).trans
    ((hweak f t).trans (mul_le_mul_right hfg C))
  exact (withDensity_apply_le w _).trans (measure_mono fun y hy ↦ ht.trans_le (hf y hy))

/-- **Necessity of `A_p` for the strong type inequality.** Let `1 < p` and let open sets be
measurable. If `∫ (M_u f)^p w dμ ≤ C ∫ f^p w dμ` for every simple function `f : X → ℝ≥0`, then
`[w]_{A_p} ≤ C`. The weight `w` need not be measurable. -/
theorem muckenhouptApConst_le_of_strongType [OpensMeasurableSpace X] (hp : 1 < p)
    (hstrong : ∀ f : SimpleFunc X ℝ≥0,
      ∫⁻ x, uncenteredMaximalFunction μ f x ^ p * w x ∂μ ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p * w x ∂μ) :
    μ.muckenhouptApConst p w ≤ C := by
  have hp0 : 0 < p := one_pos.trans hp
  refine muckenhouptApConst_le_of_setLAverage_rpow_mul_le hp fun g x r ↦ ?_
  obtain ⟨f, hf, hfg⟩ := exists_setLAverage_le_uncenteredMaximalFunction hp0 w g x r
  refine ((lintegral_const_mul_le _ _).trans ?_).trans
    ((hstrong f).trans (mul_le_mul_right hfg C))
  refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (hf y hy) hp0.le) _

end MeasureTheory.Measure
