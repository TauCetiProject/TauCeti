/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Brownian bridges between two space-time points

The Brownian bridge of rate `θ` from `(a, x)` to `(b, y)` is the affine interpolation of the end
values plus a standard Brownian bridge run on `[a, b]` and scaled by `√(θ (b - a))`. This file
defines the map `TauCeti.bridgePath` that carries a path on `[0, 1]` to such a path, so that the
law of the bridge is the image of `TauCeti.standardBrownianBridgeMeasure`, and computes its mean
and variance. The rate is the variance of the increments of the underlying Brownian motion per
unit time: the variance at time `t` is `θ (t - a) (b - t) / (b - a)`.

## Main definitions

* `TauCeti.bridgePath`: the path from `(a, x)` to `(b, y)` built from a path on `[0, 1]`.

## Main results

* `TauCeti.bridgePath_left`, `TauCeti.bridgePath_right`: the end values.
* `TauCeti.integral_bridgePath`, `TauCeti.variance_bridgePath`: mean and variance at each time.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definition 2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace TauCeti

/-- The path from `(a, x)` to `(b, y)` that a path `X` on `[0, 1]` gives by affine interpolation of
the end values and diffusive scaling at rate `θ`: at time `t` it is
`x + ((t - a) / (b - a)) * (y - x) + √(θ * (b - a)) * X ((t - a) / (b - a))`, with the argument of
`X` clamped to `[0, 1]`. When `X` is a standard Brownian bridge and `a < b`, `0 ≤ θ`, its
restriction to `[a, b]` is the Brownian bridge of rate `θ` from `(a, x)` to `(b, y)`. -/
noncomputable def bridgePath (a b θ x y : ℝ) (X : C(I, ℝ)) : C(ℝ, ℝ) where
  toFun t := x + (t - a) / (b - a) * (y - x) +
    √(θ * (b - a)) * X (projIcc 0 1 zero_le_one ((t - a) / (b - a)))
  continuous_toFun := by fun_prop

/-- The value of `bridgePath` at time `t`. -/
theorem bridgePath_apply (a b θ x y : ℝ) (X : C(I, ℝ)) (t : ℝ) :
    bridgePath a b θ x y X t = x + (t - a) / (b - a) * (y - x) +
      √(θ * (b - a)) * X (projIcc 0 1 zero_le_one ((t - a) / (b - a))) := (rfl)

/-- The path starts at `x` when `X` starts at `0`. -/
theorem bridgePath_left (a b θ x y : ℝ) {X : C(I, ℝ)} (hX : X 0 = 0) :
    bridgePath a b θ x y X a = x := by
  simp [bridgePath_apply, hX]

/-- The path ends at `y` when `X` ends at `0`. -/
theorem bridgePath_right {a b : ℝ} (hab : a ≠ b) (θ x y : ℝ) {X : C(I, ℝ)} (hX : X 1 = 0) :
    bridgePath a b θ x y X b = y := by
  simp [bridgePath_apply, hX, div_self (sub_ne_zero.2 hab.symm)]

/-- `bridgePath` is jointly continuous in the end values, the path on `[0, 1]` and the time. -/
@[fun_prop]
theorem continuous_uncurry_bridgePath (a b θ : ℝ) :
    Continuous fun p : (ℝ × ℝ) × C(I, ℝ) × ℝ ↦ bridgePath a b θ p.1.1 p.1.2 p.2.1 p.2.2 := by
  simp only [bridgePath_apply]
  fun_prop

/-- The mean of the bridge from `(a, x)` to `(b, y)` interpolates its end values. -/
theorem integral_bridgePath (a b θ x y t : ℝ) :
    ∫ X, bridgePath a b θ x y X t ∂standardBrownianBridgeMeasure =
      x + (t - a) / (b - a) * (y - x) := by
  have hint (u : I) : Integrable (fun X : C(I, ℝ) ↦ X u) standardBrownianBridgeMeasure :=
    (isGaussianProcess_eval_standardBrownianBridgeMeasure.hasGaussianLaw_eval u).integrable
  simp only [bridgePath_apply]
  rw [integral_add (integrable_const _) ((hint _).const_mul _), integral_const_mul,
    integral_eval_standardBrownianBridgeMeasure]
  simp

/-- The variance of the rate-`θ` bridge on `[a, b]` at time `t` is
`θ * (t - a) * (b - t) / (b - a)`. -/
theorem variance_bridgePath {a b θ : ℝ} (hθ : 0 ≤ θ) (x y : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    Var[fun X ↦ bridgePath a b θ x y X t; standardBrownianBridgeMeasure] =
      θ * (t - a) * (b - t) / (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.2 (ht.1.trans ht.2)
  have hu : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 ht.1) hba, div_le_one_of_le₀ (sub_le_sub_right ht.2 a) hba⟩
  simp only [bridgePath_apply]
  rw [variance_const_add
    ((ContinuousMap.measurable_eval _).const_mul _).aestronglyMeasurable, variance_const_mul,
    variance_eval_standardBrownianBridgeMeasure, projIcc_of_mem _ hu,
    Real.sq_sqrt (mul_nonneg hθ hba)]
  rcases hba.eq_or_lt with h | h
  · simp [← h]
  · field_simp
    ring

end TauCeti
