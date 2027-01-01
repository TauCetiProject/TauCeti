/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Centred finite product measures

A finite product of centred probability measures on separable Banach spaces is centred. The factors
may be different measures on different spaces.

## Main statements

* `MeasureTheory.integral_id_pi_eq_zero`: if each factor has mean zero, then so has the product.
-/

public section

namespace MeasureTheory

/-- A finite product of probability measures with mean zero has mean zero. Integrability is not
assumed: the Bochner integral of a function that is not integrable is zero. -/
theorem integral_id_pi_eq_zero {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, OpensMeasurableSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, ∫ x, x ∂μ i = 0) : ∫ x, x ∂Measure.pi μ = 0 := by
  by_cases h : Integrable (fun x : ∀ i, E i ↦ x) (Measure.pi μ)
  · funext i
    rw [eval_integral (f := fun x ↦ x) (fun i ↦ h.eval i), integral_eval, hμ i, Pi.zero_apply]
  · exact integral_undef h

end MeasureTheory
