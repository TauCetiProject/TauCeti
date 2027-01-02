/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Mean and variance of real Gaussian random variables

This file transports the mean and variance formulas for `gaussianReal m v` to random variables
with that law.

## Main results

* `ProbabilityTheory.HasLaw.integral_gaussianReal` identifies the expectation with `m`.
* `ProbabilityTheory.HasLaw.variance_gaussianReal` identifies the variance with `v`.
* `ProbabilityTheory.HasGaussianLaw.hasLaw_gaussianReal` identifies the canonical parameterized
  Gaussian law of a real Gaussian random variable.
-/

public section

open MeasureTheory ProbabilityTheory in
open scoped NNReal in
/-- The second moment of a real Gaussian distribution is its variance plus its squared mean. -/
theorem TauCeti.Probability.integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal m v = v + m ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 ENNReal.ofNat_ne_top)
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at h
  linarith

namespace ProbabilityTheory.HasLaw

open MeasureTheory
open scoped ENNReal Nat NNReal Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}

/-- The expectation of a real Gaussian random variable is its mean parameter. -/
theorem integral_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, X ω ∂P = m := by
  rw [hX.integral_eq, integral_id_gaussianReal]

/-- The variance of a real Gaussian random variable is its variance parameter. -/
theorem variance_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    variance X P = v := by
  rw [hX.variance_eq, variance_id_gaussianReal]

/-- The second raw moment of a real Gaussian random variable. -/
theorem integral_sq_gaussianReal (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, X ω ^ 2 ∂P = v + m ^ 2 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ 2), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory.HasGaussianLaw

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A real Gaussian random variable has the Gaussian law parameterized by its mean and variance. -/
theorem hasLaw_gaussianReal (hX : HasGaussianLaw X P) :
    HasLaw X (gaussianReal P[X] Var[X; P].toNNReal) P :=
  ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩

end ProbabilityTheory.HasGaussianLaw
