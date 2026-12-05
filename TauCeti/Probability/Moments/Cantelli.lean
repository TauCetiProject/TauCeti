/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Cantelli's inequality and the variance form of Paley–Zygmund

A square-integrable real variable exceeds any level below its mean with probability at least
the squared gap divided by the sum of the variance and the squared gap. The strict lower event
gives the sharp non-strict upper and lower deviation bounds of Cantelli by taking complements.

For the second-moment method, see Boucheron, Lugosi and Massart,
*Concentration Inequalities*, Exercise 2.4, and Ledoux, *The Concentration of Measure
Phenomenon*, (8.12).
-/

public section

open MeasureTheory Measure

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- The squared gap from a level to the mean bounds the probability of strictly exceeding that
level from below. Neither the observation nor the level needs to be nonnegative. -/
theorem sq_sub_le_measureReal_lt_mul_variance_add_sq (hX : MemLp X 2 μ) {a : ℝ}
    (ha : a ≤ ∫ ω, X ω ∂μ) :
    ((∫ ω, X ω ∂μ) - a) ^ 2 ≤ μ.real {ω | a < X ω} *
      (variance X μ + ((∫ ω, X ω ∂μ) - a) ^ 2) := by
  let Z := fun ω ↦ X ω - a
  let S := {ω | a < X ω}
  have hZ : MemLp Z 2 μ := hX.sub (memLp_const a)
  have hi := hZ.integrable one_le_two
  have he : (∫ ω, Z ω ∂μ) = (∫ ω, X ω ∂μ) - a := by
    simp [Z, integral_sub (hX.integrable one_le_two) (integrable_const a)]
  have hs : NullMeasurableSet S μ := nullMeasurableSet_lt aemeasurable_const hX.aemeasurable
  have hc : ∫ ω in Sᶜ, Z ω ∂μ ≤ 0 := by
    apply integral_nonpos_of_ae
    apply (ae_restrict_iff'₀ hs.compl).2
    apply ae_of_all
    exact fun ω hω ↦ sub_nonpos.mpr (not_lt.mp hω)
  have hgap : (∫ ω, X ω ∂μ) - a ≤ ∫ ω in S, Z ω ∂μ := by
    linarith [integral_add_compl₀ hs hi]
  have hv := variance_eq_sub hZ
  rw [variance_sub_const hX.aestronglyMeasurable a, he] at hv
  simp only [Pi.pow_apply] at hv
  calc
    _ ≤ (∫ ω in S, Z ω ∂μ) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr ha) hgap 2
    _ ≤ μ.real S * ∫ ω in S, Z ω ^ 2 ∂μ :=
      TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq Z S (measure_ne_top _ _)
        hZ.integrable_sq.integrableOn
    _ ≤ μ.real S * ∫ ω, Z ω ^ 2 ∂μ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hZ.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)) measureReal_nonneg
    _ = _ := congrArg (μ.real S * ·) (by linarith)

/-- The signed variance form of Paley–Zygmund. A fraction at a negative threshold is allowed. -/
theorem paleyZygmund_variance (hX : MemLp X 2 μ) (hm : 0 ≤ ∫ ω, X ω ∂μ) {θ : ℝ} (hθ : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, X ω ∂μ) ^ 2 ≤ μ.real {ω | θ * ∫ x, X x ∂μ < X ω} *
      (variance X μ + (1 - θ) ^ 2 * (∫ ω, X ω ∂μ) ^ 2) := by
  have he (m : ℝ) : (m - θ * m) ^ 2 = (1 - θ) ^ 2 * m ^ 2 := by ring
  simpa only [he] using sq_sub_le_measureReal_lt_mul_variance_add_sq hX
    (mul_le_of_le_one_left hm hθ)

/-- Cantelli's lower-tail bound for a positive deviation from the mean. -/
theorem measureReal_le_mean_sub_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | X ω ≤ (∫ x, X x ∂μ) - t} ≤ variance X μ / (variance X μ + t ^ 2) := by
  let m := ∫ x, X x ∂μ
  have hb := sq_sub_le_measureReal_lt_mul_variance_add_sq hX (a := m - t) (by dsimp [m]; linarith)
  change (m - (m - t)) ^ 2 ≤ μ.real {ω | m - t < X ω} * (variance X μ + (m - (m - t)) ^ 2)
    at hb
  rw [sub_sub_cancel] at hb
  have hc := probReal_compl_eq_one_sub₀ (μ := μ)
    (nullMeasurableSet_lt (aemeasurable_const (b := m - t)) hX.aemeasurable)
  have he : {ω | m - t < X ω}ᶜ = {ω | X ω ≤ m - t} := by ext; simp
  rw [he] at hc
  change μ.real {ω | X ω ≤ m - t} ≤ _
  rw [hc, le_div_iff₀ (add_pos_of_nonneg_of_pos (variance_nonneg _ _) (sq_pos_of_pos ht))]
  linarith

/-- Cantelli's upper-tail bound, including observations exactly at the deviation threshold. -/
theorem measureReal_mean_add_le_le_variance_div (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | (∫ x, X x ∂μ) + t ≤ X ω} ≤ variance X μ / (variance X μ + t ^ 2) := by
  have hb := measureReal_le_mean_sub_le_variance_div hX.neg ht
  simp only [Pi.neg_apply, integral_neg, variance_neg] at hb
  convert hb using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro he <;> linarith

end ProbabilityTheory
