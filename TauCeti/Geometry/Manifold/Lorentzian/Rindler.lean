/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The uniformly accelerated curve in the Minkowski plane

For `a ≠ 0`, the curve `τ ↦ (sinh (a τ) / a, cosh (a τ) / a)` in the Minkowski
plane with coordinates `(t, x)` is the standard example of a future timelike
curve of constant proper acceleration. This file proves its elementary
kinematics in coordinates:

- it lies on the hyperbola `x² - t² = 1 / a²`;
- its velocity is future timelike and has Lorentzian speed `1`, so the
  parameter `τ` is already arc length (proper time): no reparametrization is
  needed to normalize it;
- its acceleration satisfies `x''² - t''² = a²`.

These are the coordinate facts about unit-speed future timelike curves in
`ℝ^{1+1}` that the causal-curve length theory is checked against: the
Lorentzian length of this curve over a parameter interval is the length of
the interval, by the unit-speed normalization proved here.

## References

- W. Rindler, *Kruskal space and the uniformly accelerated frame*,
  Am. J. Phys. 34 (1966) 1174.
-/

@[expose] public section

namespace TauCeti.Rindler

/-- The time coordinate of the uniformly accelerated curve of acceleration `a`. -/
noncomputable def time (a τ : ℝ) : ℝ := Real.sinh (a * τ) / a

/-- The space coordinate of the uniformly accelerated curve of acceleration `a`. -/
noncomputable def space (a τ : ℝ) : ℝ := Real.cosh (a * τ) / a

variable {a : ℝ}

lemma hasDerivAt_time (ha : a ≠ 0) (τ : ℝ) : HasDerivAt (time a) (Real.cosh (a * τ)) τ := by
  have h := (HasDerivAt.sinh ((hasDerivAt_id τ).const_mul a)).div_const a
  simp only [id, mul_one, mul_div_assoc, div_self ha] at h
  exact h

lemma hasDerivAt_space (τ : ℝ) : HasDerivAt (space a) (Real.sinh (a * τ)) τ := by
  by_cases ha : a = 0
  · subst ha
    have hspace : space 0 = fun _ => (0 : ℝ) := by
      funext s
      simp [space]
    rw [hspace]
    simpa using hasDerivAt_const τ (0 : ℝ)
  · have h := (HasDerivAt.cosh ((hasDerivAt_id τ).const_mul a)).div_const a
    simp only [id, mul_one, mul_div_assoc, div_self ha] at h
    exact h

/-- **The curve lies on the hyperbola** `x² - t² = 1 / a²`. -/
lemma sq_sub_sq (τ : ℝ) : space a τ ^ 2 - time a τ ^ 2 = 1 / a ^ 2 := by
  unfold space time
  have h : Real.cosh (a * τ) ^ 2 - Real.sinh (a * τ) ^ 2 = 1 := by
    rw [Real.cosh_sq]
    ring
  rw [div_pow, div_pow, ← sub_div, h]

/-- **The parameter is proper time**: the velocity `(cosh, sinh)` satisfies
`t'² - x'² = 1`. -/
lemma velocity_norm (ha : a ≠ 0) (τ : ℝ) :
    deriv (time a) τ ^ 2 - deriv (space a) τ ^ 2 = 1 := by
  rw [(hasDerivAt_time ha τ).deriv, (hasDerivAt_space τ).deriv, Real.cosh_sq]
  ring

/-- The velocity is future-directed: its time component is positive. -/
lemma deriv_time_pos (ha : a ≠ 0) (τ : ℝ) : 0 < deriv (time a) τ := by
  rw [(hasDerivAt_time ha τ).deriv]
  exact Real.cosh_pos _

/-- The velocity is timelike: `x'² < t'²`. Together with `deriv_time_pos` this
says the velocity is future timelike at every parameter. -/
lemma velocity_timelike (ha : a ≠ 0) (τ : ℝ) :
    deriv (space a) τ ^ 2 < deriv (time a) τ ^ 2 := by
  have h := velocity_norm ha τ
  linarith

/-- **Arc-length normalization**: the Lorentzian speed
`√(t'² - x'²)` is identically `1`, so `τ` is already an arc-length parameter
and the Lorentzian length of the curve over a parameter interval is the
length of the interval. -/
lemma lorentzian_speed_eq_one (ha : a ≠ 0) (τ : ℝ) :
    Real.sqrt (deriv (time a) τ ^ 2 - deriv (space a) τ ^ 2) = 1 := by
  rw [velocity_norm ha τ, Real.sqrt_one]

lemma hasDerivAt_deriv_time (τ : ℝ) :
    HasDerivAt (deriv (time a)) (a * Real.sinh (a * τ)) τ := by
  by_cases ha : a = 0
  · subst ha
    have htime : time 0 = fun _ => (0 : ℝ) := by
      funext s
      simp [time]
    have hd : deriv (time 0) = fun _ => (0 : ℝ) := by
      funext s
      simp [htime]
    rw [hd]
    simpa using hasDerivAt_const τ (0 : ℝ)
  · have h := HasDerivAt.cosh ((hasDerivAt_id τ).const_mul a)
    have hd : deriv (time a) = fun s => Real.cosh (a * s) :=
      funext fun s => (hasDerivAt_time ha s).deriv
    rw [hd]
    simpa [mul_comm] using h

lemma hasDerivAt_deriv_space (τ : ℝ) :
    HasDerivAt (deriv (space a)) (a * Real.cosh (a * τ)) τ := by
    by_cases ha : a = 0
  · subst ha
    have hspace : space 0 = fun _ => (0 : ℝ) := by
      funext s
      simp [space]
    have hd : deriv (space 0) = fun _ => (0 : ℝ) := by
      funext s
      simp [hspace]
    rw [hd]
    simpa using hasDerivAt_const τ (0 : ℝ)
  · have h := HasDerivAt.sinh ((hasDerivAt_id τ).const_mul a)
    have hd : deriv (space a) = fun s => Real.sinh (a * s) :=
      funext fun s => (hasDerivAt_space s).deriv
    rw [hd]
    simpa [mul_comm] using h

/-- **The proper acceleration is `a`**: `x''² - t''² = a²`. The squared form
needs no sign hypothesis on `a`. -/
lemma acceleration_norm (τ : ℝ) :
    deriv (deriv (space a)) τ ^ 2 - deriv (deriv (time a)) τ ^ 2 = a ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    have htime : time 0 = fun _ => (0 : ℝ) := by
      funext s
      simp [time]
    have hspace : space 0 = fun _ => (0 : ℝ) := by
      funext s
      simp [space]
    have hd1 : deriv (deriv (time 0)) τ = 0 := by
      have h1 : deriv (time 0) = fun _ => (0 : ℝ) := by
        funext s
        simp [htime]
      rw [h1]
      simp
    have hd2 : deriv (deriv (space 0)) τ = 0 := by
      have h2 : deriv (space 0) = fun _ => (0 : ℝ) := by
        funext s
        simp [hspace]
      rw [h2]
      simp
    rw [hd1, hd2]
    norm_num
  · rw [(hasDerivAt_deriv_space τ).deriv, (hasDerivAt_deriv_time τ).deriv]
    have h := Real.cosh_sq (a * τ)
    linear_combination a ^ 2 * h

end TauCeti.Rindler
