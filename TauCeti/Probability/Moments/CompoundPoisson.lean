/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Integral.Bochner.ExpNeg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compound Poisson Laplace transform

A size-bias identity determines the Laplace transform at one by a differential equation
with initial value one. The jump measure may have infinite mass but must have finite first moment.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- Let `π` be a probability measure and `ν` a measure with finite mean on `[0, ∞]`. If
`∫ y exp (-T y) dπ = ∫ y exp (-T y) dν * ∫ exp (-T y) dπ` for every `T`, then
`∫ exp (-y) dπ = exp (-∫ (1 - exp (-y)) dν)`. -/
theorem lintegral_expNeg_eq_expNeg_of_forall_lintegral_mul_expNeg_eq
    {π ν : Measure ℝ≥0∞} [IsProbabilityMeasure π]
    (hν : ∫⁻ y, y ∂ν ≠ ∞)
    (h : ∀ T : ℝ≥0∞, ∫⁻ y, y * ENNReal.expNeg (T * y) ∂π =
      (∫⁻ y, y * ENNReal.expNeg (T * y) ∂ν) * ∫⁻ y, ENNReal.expNeg (T * y) ∂π) :
    ∫⁻ y, ENNReal.expNeg y ∂π = ENNReal.expNeg (∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν) := by
  have hπ : ∫⁻ y, y ∂π ≠ ∞ := by simpa [h 0] using (h 0).trans_ne (by simpa using hν)
  have hπfin : ∀ᵐ y ∂π, y ≠ ∞ := (ae_lt_top measurable_id hπ).mono fun _ h ↦ h.ne
  have hνfin : ∀ᵐ y ∂ν, y ≠ ∞ := (ae_lt_top measurable_id hν).mono fun _ h ↦ h.ne
  have hY := integrable_toReal_of_lintegral_ne_top aemeasurable_id' hπ
  have hF := integrable_toReal_of_lintegral_ne_top aemeasurable_id' hν
  have hY0 : 0 ≤ᵐ[π] fun y ↦ y.toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hF0 : 0 ≤ᵐ[ν] fun y ↦ y.toReal := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  let C (t : ℝ) : ℝ := ∫ y, (1 - Real.exp (-(t * y.toReal))) ∂ν
  let D (t : ℝ) : ℝ := ∫ y, (1 - Real.exp (-(t * y.toReal))) ∂π
  have hD {t : ℝ} (ht : 0 ≤ t) :
      1 - D t = (∫⁻ y, ENNReal.expNeg (ENNReal.ofReal t * y) ∂π).toReal := by
    have hi := (integrable_const (1 : ℝ)).sub (hY.one_sub_exp_neg_mul hY0 ht)
    simp only [Pi.sub_def, sub_sub_cancel] at hi
    rw [← integral_exp_neg_toReal (by fun_prop)
      (hπfin.mono fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top)]
    simp only [D, integral_sub (integrable_const (1 : ℝ)) hi, integral_const, probReal_univ,
      one_smul, sub_sub_cancel, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
  -- `(1 - D t) * exp (C t)` has derivative `0` on `[0, ∞)`.
  have hderiv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t ↦ (1 - D t) * Real.exp (C t)) 0 (Ici 0) t := by
    convert ((hY.hasDerivWithinAt_integral_one_sub_exp_neg_mul hY0 t).const_sub 1).mul
      (hF.hasDerivWithinAt_integral_one_sub_exp_neg_mul hF0 t).exp using 1
    rw [integral_toReal_mul_exp_neg aemeasurable_id' hπfin ht, h, ENNReal.toReal_mul, ← hD ht,
      integral_toReal_mul_exp_neg aemeasurable_id' hνfin ht]
    ring
  have h1 := constant_of_has_deriv_right_zero
    (fun t ht ↦ ((hderiv t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t ht ↦ (hderiv t ht.1).mono (Ici_subset_Ici.2 ht.1)) 1 (right_mem_Icc.2 zero_le_one)
  have hI : ∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν ≠ ∞ :=
    ne_top_of_le_ne_top hν (lintegral_mono ENNReal.one_sub_expNeg_le)
  have hC : C 1 = (∫⁻ y, 1 - (ENNReal.expNeg y : ℝ≥0∞) ∂ν).toReal := by
    simpa [C] using integral_one_sub_exp_neg_toReal aemeasurable_id' hνfin
  have h2 : (∫⁻ y, ENNReal.expNeg y ∂π).toReal * Real.exp (C 1) = 1 := by
    have h0 := hD zero_le_one
    rw [ENNReal.ofReal_one] at h0
    simp only [one_mul] at h0
    rw [← h0, h1]
    simp [C, D]
  rw [ENNReal.coe_expNeg_eq_ofReal hI, ← hC, Real.exp_neg, ← eq_inv_of_mul_eq_one_left h2]
  exact (ENNReal.ofReal_toReal
    ((lintegral_coe_expNeg_le_one _).trans_lt ENNReal.one_lt_top).ne).symm

end TauCeti.Probability
