/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Entropy on a finite state space

On a finite state space with measurable singletons, entropy is continuous in the observable
for a finite reference measure. Squaring and taking entropy preserves the limit of strictly
positive approximations to a nonnegative test function. For a probability measure, the
square of every real observable has nonnegative entropy, and some square has nonzero entropy
unless the measure is a point mass. On `Bool`, `MeasureTheory.Measure.entropy_bool` writes the
entropy out in terms of the two masses, and
`MeasureTheory.Measure.entropy_bool_indicator_false` evaluates it at the indicator of `false`.
-/

public section

namespace MeasureTheory.Measure

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a finite reference measure on a finite state space with measurable singletons,
entropy is continuous in the observable. -/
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

/-- On a finite probability space with measurable singletons, the square of any real
observable has nonnegative entropy. -/
theorem entropy_sq_nonneg_finite (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ) :
    0 ≤ μ.entropy (fun x => f x ^ 2) :=
  μ.entropy_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
    Integrable.of_finite Integrable.of_finite

/-- On a finite probability space with measurable singletons and no atom of full mass, the
square of some observable has nonzero entropy: the indicator of a state of mass `p ∈ (0, 1)`
has squared entropy `-p log p`. -/
theorem exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one (μ : Measure S)
    [IsProbabilityMeasure μ] (h : ∀ x, μ.real {x} < 1) :
    ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0 := by
  let := Fintype.ofFinite S
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun x => μ.real {x}) (by simp [sum_measureReal_singleton])
  have hp : 0 < μ.real {x} := measureReal_nonneg.lt_of_ne' hx
  refine ⟨({x} : Set S).indicator 1, ?_⟩
  have hsq : (fun z => ({x} : Set S).indicator (1 : S → ℝ) z ^ 2) = ({x} : Set S).indicator 1 := by
    funext z
    by_cases hz : z = x <;> simp [hz]
  have hlog : (fun z => ({x} : Set S).indicator (1 : S → ℝ) z *
      Real.log (({x} : Set S).indicator (1 : S → ℝ) z)) = fun _ => 0 := by
    funext z
    by_cases hz : z = x <;> simp [hz]
  rw [hsq, entropy_def, hlog, integral_zero, integral_indicator_one (measurableSet_singleton x),
    zero_sub, neg_ne_zero]
  exact mul_ne_zero hx (Real.log_ne_zero_of_pos_of_ne_one hp (h x).ne)

/-- The entropy of a function `g` on `Bool` is
`π₀ g₀ log g₀ + π₁ g₁ log g₁ - m log m`, where `π₀ = π {false}`, `π₁ = π {true}`, `g₀ = g false`,
`g₁ = g true` and `m = π₀ g₀ + π₁ g₁`. -/
theorem entropy_bool (π : Measure Bool) [IsFiniteMeasure π] (g : Bool → ℝ) :
    π.entropy g = π.real {false} * (g false * Real.log (g false)) +
      π.real {true} * (g true * Real.log (g true)) -
      (π.real {false} * g false + π.real {true} * g true) *
        Real.log (π.real {false} * g false + π.real {true} * g true) := by
  rw [entropy_def, integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul]
  ring_nf

/-- Under a finite measure on `Bool` charging `false` with `p`, the indicator of `false` has
entropy `-p log p`. -/
theorem entropy_bool_indicator_false (π : Measure Bool) [IsFiniteMeasure π] :
    π.entropy (fun x => if x then 0 else 1) = -(π.real {false} * Real.log (π.real {false})) := by
  rw [entropy_bool]
  simp

end MeasureTheory.Measure
