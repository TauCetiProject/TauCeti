/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Integrals of indicators valued in `Bool`

A `Bool`-valued random variable `f` is read as the number `(f ω).toNat`, which is `0` or `1`. Under
a finite measure this number is integrable, and so is its difference with a constant. Under a
probability measure on `Bool` giving mass `p` to `true`, its mean absolute deviation is
`2 p (1 - p)`.

## Main statements

* `AEMeasurable.integrable_toNat_sub`: a shifted indicator is integrable;
* `MeasureTheory.integral_abs_toNat_sub_measureReal_true`: the mean absolute deviation.
-/

public section

open MeasureTheory

/-- Under a finite measure, a `Bool`-valued indicator minus a constant is integrable. -/
theorem AEMeasurable.integrable_toNat_sub {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → Bool} (hf : AEMeasurable f μ) (c : ℝ) :
    Integrable (fun ω ↦ ((f ω).toNat : ℝ) - c) μ :=
  (Integrable.of_finite (μ := μ.map f) (f := fun x : Bool ↦ (x.toNat : ℝ) - c)).comp_aemeasurable hf

namespace MeasureTheory

/-- The mean absolute deviation of an indicator with success probability `p` is `2 p (1 - p)`. -/
theorem integral_abs_toNat_sub_measureReal_true {μ : Measure Bool} [IsProbabilityMeasure μ] :
    ∫ x, |(x.toNat : ℝ) - μ.real {true}| ∂μ = 2 * (μ.real {true} * (1 - μ.real {true})) := by
  have h1 : μ.real {true} ≤ 1 := measureReal_le_one
  rw [integral_fintype .of_finite, Fintype.sum_bool, measureReal_singleton_false, probReal_univ]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (measureReal_nonneg (μ := μ))]
  ring

end MeasureTheory
