/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The primitive of a mean-subtracted function

`PeriodicAveraging.primitive` is the zero-based primitive of the mean-subtracted function
used to solve the homological equation in periodic averaging.
`PeriodicAveraging.primitive_zero` states that it vanishes at zero, and
`PeriodicAveraging.hasDerivAt_primitive` gives the derivative `f t - mean P f` for continuous
`f` with values in a complete real normed space.
-/

public section

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The oriented integral from `0` to `t` of `f` with its period mean over `P` subtracted.
Neither periodicity of `f` nor positivity of `P` is required. -/
noncomputable def primitive (P : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in 0..t, f s - mean P f

/-- The mean-subtracted primitive at `t` is the oriented integral from `0` to `t`
of `f s - mean P f`. -/
theorem primitive_def (P : ℝ) (f : ℝ → E) (t : ℝ) :
    primitive P f t = ∫ s in 0..t, f s - mean P f := by
  rfl

/-- The mean-subtracted primitive vanishes at `0`. -/
@[simp] theorem primitive_zero (P : ℝ) (f : ℝ → E) : primitive P f 0 = 0 := by
  rw [primitive_def, intervalIntegral.integral_same]

/-- For continuous `f` with values in a complete real normed space, the derivative of
`primitive P f` at `t` is `f t - mean P f`. -/
theorem hasDerivAt_primitive [CompleteSpace E] (P : ℝ) {f : ℝ → E}
    (hf : Continuous f) (t : ℝ) : HasDerivAt (primitive P f) (f t - mean P f) t := by
  have hcont : Continuous (fun s => f s - mean P f) := hf.sub continuous_const
  have h := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  convert h using 1
  funext x
  exact primitive_def P f x

end TauCeti.PeriodicAveraging
