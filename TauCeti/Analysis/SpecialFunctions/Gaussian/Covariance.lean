/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Defs

/-!
# The Gaussian covariance function

The Gaussian covariance `ρ exp (-(‖x‖ / α)²)` (`TauCeti.gaussianCovariance`), with amplitude `ρ`
and scale `α`, as a function on a normed space. Its Fourier transform is
`TauCeti.fourier_gaussianCovariance`, in
`TauCeti/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean`.

## Main declarations

* `TauCeti.gaussianCovariance`: the Gaussian covariance `ρ exp (-(‖x‖ / α)²)`, with its value
  `ρ` (the amplitude) at the origin, `TauCeti.gaussianCovariance_zero`.

## References

* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, Table 2, p. 863.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2024 (hal-02460214v2), Example 5.6.11, p. 281.
-/

public section

namespace TauCeti

variable {V : Type*}

/-- The **Gaussian covariance** `ρ exp (-(‖x‖ / α)²)` with amplitude `ρ` and scale `α`. -/
noncomputable def gaussianCovariance [Norm V] (ρ α : ℝ) (x : V) : ℂ :=
  ρ * Real.exp (-(‖x‖ / α) ^ 2)

/-- The Gaussian covariance is `ρ exp (-(‖x‖ / α)²)`. -/
theorem gaussianCovariance_def [Norm V] (ρ α : ℝ) (x : V) :
    gaussianCovariance ρ α x = ρ * Real.exp (-(‖x‖ / α) ^ 2) :=
  (rfl)

/-- The Gaussian covariance at the origin is the amplitude `ρ`. -/
@[simp]
theorem gaussianCovariance_zero [SeminormedAddGroup V] (ρ α : ℝ) :
    gaussianCovariance ρ α (0 : V) = ρ := by
  simp [gaussianCovariance_def]

end TauCeti
