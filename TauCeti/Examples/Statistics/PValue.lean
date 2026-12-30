/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Testing.PValue
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Checks of p-variables and calibrators

* The function `f u = u ^ (-1/2) / 2` on `[0, 1]`, extended by `0`, has integral `1`, so it is a
  calibrator. It turns the p-value `1/100` into the e-value `5`, while `1 / p = 100`.
* The function `u⁻¹` on `[0, 1]`, extended by `0`, is not a calibrator: its integral is infinite.
* The bound of Markov's inequality is attained: if `A` is measurable with `0 < μ A = α < ∞`, the
  inverse of `α⁻¹ 1_A` is a p-variable for `μ`, and the event that it is at most `α` has measure
  `α`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.PValue

/-! ### Calibrators -/

/-- The function `u ^ (-1/2) / 2` on `[0, 1]`, extended by `0`. -/
noncomputable def sqrtCalibrator (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u ≤ 1 then u ^ (-1 / 2 : ℝ) / 2 else 0

/-- The values of `sqrtCalibrator` on `[0, 1]`. -/
@[simp]
theorem sqrtCalibrator_of_le_one {u : ℝ≥0∞} (hu : u ≤ 1) :
    sqrtCalibrator u = u ^ (-1 / 2 : ℝ) / 2 :=
  ite_eq_left hu

/-- The function `sqrtCalibrator` vanishes on `(1, ∞]`. -/
@[simp]
theorem sqrtCalibrator_of_one_lt {u : ℝ≥0∞} (hu : 1 < u) : sqrtCalibrator u = 0 :=
  ite_eq_right hu.not_ge

/-- The function `sqrtCalibrator` is nonincreasing. -/
theorem antitone_sqrtCalibrator : Antitone sqrtCalibrator := by
  have h : Antitone fun u : ℝ≥0∞ ↦ u ^ (-1 / 2 : ℝ) / 2 := fun _ _ huv ↦
    ENNReal.div_le_div_right (ENNReal.rpow_le_rpow_of_nonpos huv (by norm_num)) 2
  convert (IsLowerSet.Iic 1).antitone_indicator (h.antitoneOn _) fun _ _ ↦ zero_le using 1
  ext u
  simp [sqrtCalibrator, indicator_apply]

/-- The function `sqrtCalibrator` has integral `1` on `[0, 1]`. -/
theorem lintegral_sqrtCalibrator :
    ∫⁻ u in Icc (0 : ℝ) 1, sqrtCalibrator (ENNReal.ofReal u) = 1 := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have h : ∀ u ∈ Ioo (0 : ℝ) 1,
      sqrtCalibrator (ENNReal.ofReal u) = ENNReal.ofReal (u ^ (-1 / 2 : ℝ)) / 2 := fun u hu ↦ by
    rw [sqrtCalibrator_of_le_one (ENNReal.ofReal_le_one.2 hu.2.le),
      ENNReal.ofReal_rpow_of_pos hu.1]
  rw [setLIntegral_congr_fun measurableSet_Ioo h]
  simp only [div_eq_mul_inv _ (2 : ℝ≥0∞)]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one]
  norm_num
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- The function `sqrtCalibrator` turns every p-variable into a function with integral at most `1`
for every measure of the null. -/
example {𝓧 : Type*} [MeasurableSpace 𝓧] {S : Set (Measure 𝓧)} {p : 𝓧 → ℝ≥0∞} (hp : IsPVar p S)
    {μ : Measure 𝓧} (hμ : μ ∈ S) : ∫⁻ ω, sqrtCalibrator (p ω) ∂μ ≤ 1 :=
  hp.lintegral_comp_le_one hμ antitone_sqrtCalibrator (fun _ ↦ sqrtCalibrator_of_one_lt)
    lintegral_sqrtCalibrator.le

/-- The p-value `1/100` gives the e-value `5`. -/
example : sqrtCalibrator 100⁻¹ = 5 := by
  have h : (100 : ℝ≥0∞) = 10 ^ (2 : ℝ) := by norm_num
  rw [sqrtCalibrator_of_le_one (by simp), neg_div, ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv, h,
    ← ENNReal.rpow_mul]
  norm_num
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- The function `u⁻¹` on `[0, 1]`, extended by `0`, is not a calibrator. -/
example : ¬ ∀ p, IsPVar p {volume.restrict (Icc (0 : ℝ) 1)} →
    ∫⁻ x in Icc (0 : ℝ) 1, (if p x ≤ 1 then (p x)⁻¹ else 0) ≤ 1 := by
  have hf : Antitone fun u : ℝ≥0∞ ↦ if u ≤ 1 then u⁻¹ else 0 := by
    convert (IsLowerSet.Iic (1 : ℝ≥0∞)).antitone_indicator
      (ENNReal.inv_strictAnti.antitone.antitoneOn _) fun _ _ ↦ zero_le using 1
    ext u
    simp [indicator_apply]
  rw [hf.forall_isPVar_lintegral_comp_le_one_iff fun u hu ↦ ite_eq_right hu.not_ge, not_le,
    setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have h : ∀ u ∈ Ioo (0 : ℝ) 1, (if ENNReal.ofReal u ≤ 1 then (ENNReal.ofReal u)⁻¹ else 0) =
      ENNReal.ofReal (u ^ (-1 : ℝ)) := fun u hu ↦ by
    rw [ite_eq_left (ENNReal.ofReal_le_one.2 hu.2.le), Real.rpow_neg_one,
      ENNReal.ofReal_inv_of_pos hu.1]
  rw [setLIntegral_congr_fun measurableSet_Ioo h,
    lintegral_ofReal_rpow_Ioo_eq_top le_rfl zero_lt_one]
  exact ENNReal.one_lt_top

/-! ### Markov's inequality -/

/-- Let `A` be a measurable set with `0 < μ A = α < ∞`. The function `X = α⁻¹ 1_A` has integral `1`,
so `X⁻¹` is a p-variable for `μ`, and the event that `X⁻¹` is at most `α` has measure exactly
`α`. -/
example {𝓧 : Type*} [MeasurableSpace 𝓧] {μ : Measure 𝓧} {A : Set 𝓧} (hA : MeasurableSet A)
    (h0 : μ A ≠ 0) (htop : μ A ≠ ∞) :
    IsPVar (A.indicator fun _ ↦ (μ A)⁻¹)⁻¹ {μ} ∧
      μ {ω | (A.indicator (fun _ ↦ (μ A)⁻¹) ω)⁻¹ ≤ μ A} = μ A := by
  constructor
  · refine (measurable_const.indicator hA).isPVar_inv_of_lintegral_le_one ?_
    simp [lintegral_indicator_const hA, ENNReal.inv_mul_cancel h0 htop]
  · congr 1
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, htop]

end TauCeti.Examples.PValue
