/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.Exp.Chamber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exponential integrals over chambers of rank zero and one

Checks of the normalisation in `MeasureTheory.setIntegral_exp_neg_sum_basis`.

* In rank zero the integral is the mass of the point.
* On the line, with the identity as the only simple root and Lebesgue measure, the integral of
  `exp(-x)` over `x > 0` is `1`, that of `exp(-2x)` is `1 / 2`, and the integral of `exp(-x)` over
  `x > log 2` is `1 / 2`.
-/

public section

open MeasureTheory Module Set

namespace TauCeti.ChamberExample

/-- In rank zero the integral over the chamber is the mass of the point. -/
theorem setIntegral_eq_measureReal_univ {ι V : Type*} [Fintype ι] [IsEmpty ι] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) (c t : ι → ℝ) :
    ∫ v in {v | ∀ i, t i < β i v}, Real.exp (-∑ i, c i * β i v) ∂μ = μ.real univ := by
  rw [setIntegral_exp_neg_sum_basis μ β (fun i ↦ isEmptyElim i)]
  simp

/-- On the line, the integral of `exp(-c x)` over `x > t` is `exp(-c t) / c`. -/
theorem setIntegral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ∫ x in Ioi t, Real.exp (-(c * x)) = Real.exp (-(c * t)) / c := by
  have h := setIntegral_exp_neg_sum_basis volume (Basis.singleton Unit ℝ).dualBasis
    (fun _ ↦ hc) fun _ ↦ t
  simpa [Ioi_def, Icc_def, measureReal_def] using h

example : ∫ x in Ioi (0 : ℝ), Real.exp (-x) = 1 := by
  simpa using setIntegral_Ioi_exp_neg_mul zero_le_one 0

example : ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) = 1 / 2 := by
  simpa using setIntegral_Ioi_exp_neg_mul zero_le_two 0

example : ∫ x in Ioi (Real.log 2), Real.exp (-x) = 1 / 2 := by
  simpa [Real.exp_neg, Real.exp_log] using setIntegral_Ioi_exp_neg_mul zero_le_one (Real.log 2)

end TauCeti.ChamberExample
