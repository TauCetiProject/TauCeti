/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Entropy on a finite state space

Entropy is continuous in the observable for a finite reference measure. In particular,
squaring and taking entropy preserves the limit of strictly positive approximations to a
nonnegative test function. For a probability measure, every nonnegative observable has
nonnegative entropy.
-/

public section

namespace MeasureTheory.Measure

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a finite reference measure on a finite state space, entropy is continuous in the
observable. -/
theorem continuous_entropy_finite (μ : Measure S) [IsFiniteMeasure μ] :
    Continuous (μ.entropy : (S → ℝ) → ℝ) := by
  let := Fintype.ofFinite S
  let m (f : S → ℝ) := ∑ x, μ.real {x} * f x
  have hm : Continuous m := by
    unfold m
    fun_prop
  have h (x : S) : Continuous (fun f : S → ℝ =>
      μ.real {x} * (f x * Real.log (f x))) :=
    (Real.continuous_mul_log.comp (continuous_apply x)).const_mul _
  simp only [funext μ.entropy_def, integral_fintype Integrable.of_finite, smul_eq_mul]
  exact (continuous_finsetSum _ (fun x _ => h x)).sub (Real.continuous_mul_log.comp hm)

/-- On a finite probability space, every nonnegative observable has nonnegative entropy. -/
theorem entropy_nonneg_finite (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.entropy f :=
  μ.entropy_nonneg (Filter.Eventually.of_forall hf) Integrable.of_finite Integrable.of_finite

/-- On a finite probability space, the square of any real observable has nonnegative entropy. -/
theorem entropy_sq_nonneg_finite (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    0 ≤ μ.entropy (fun x => f x ^ 2) :=
  μ.entropy_nonneg_finite fun x => sq_nonneg (f x)

end MeasureTheory.Measure
