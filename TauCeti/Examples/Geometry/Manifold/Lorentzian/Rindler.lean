/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone

/-!
# The uniformly accelerated curve in the Minkowski plane

For `a ≠ 0`, the curve `τ ↦ (sinh (a τ) / a, cosh (a τ) / a)` in the Minkowski
plane `ℝ^{1+1} = ℝ × ℝ` is the standard example of a future timelike curve of
constant proper acceleration. This file works the example in the Minkowski-form
API (`TauCeti.minkowskiForm`, `LinearMap.BilinForm.IsTimelike`,
`LinearMap.BilinForm.timeCone`):

- the curve lies on the hyperbola `minkowskiForm ℝ (γ τ) (γ τ) = 1 / a²`;
- its velocity `(cosh (a τ), sinh (a τ))` lies in the time cone of `(1, 0)`:
  it is future timelike at every parameter;
- its velocity has Minkowski square `-1`, so the speed
  `√(-minkowskiForm ℝ γ' γ')` is identically `1`: the parameter `τ` is already
  proper time, with no reparametrization needed to normalize it;
- its acceleration `(a sinh (a τ), a cosh (a τ))` has Minkowski square `a²`:
  the proper acceleration has magnitude `|a|`.

Coordinate forms of these facts (`t'² - x'² = 1`, `x'² < t'²`, `0 < t'`,
`x² - t² = 1 / a²`, `x''² - t''² = a²`) are recorded as corollaries.

## References

- W. Rindler, *Kruskal space and the uniformly accelerated frame*,
  Am. J. Phys. 34 (1966) 1174.
-/

public section

open LinearMap.BilinForm

namespace TauCeti.LorentzianExamples

/-- The uniformly accelerated curve of acceleration `a` in the Minkowski plane,
`τ ↦ (sinh (a τ) / a, cosh (a τ) / a)`. At `a = 0` both coordinates collapse to
`0` by junk division; see `rindlerCurve_zero`. -/
noncomputable def rindlerCurve (a : ℝ) : ℝ → ℝ × ℝ :=
  fun τ ↦ (Real.sinh (a * τ) / a, Real.cosh (a * τ) / a)

@[simp]
theorem rindlerCurve_apply (a τ : ℝ) :
    rindlerCurve a τ = (Real.sinh (a * τ) / a, Real.cosh (a * τ) / a) :=
  rfl

/-- At `a = 0` the curve collapses to the zero function. -/
@[simp]
theorem rindlerCurve_zero : rindlerCurve 0 = 0 := by
  funext τ
  simp [rindlerCurve]

variable {a : ℝ}

/-- The time coordinate of the curve has derivative `cosh (a τ)`. -/
theorem hasDerivAt_rindlerCurve_fst (ha : a ≠ 0) (τ : ℝ) :
    HasDerivAt (fun s => (rindlerCurve a s).1) (Real.cosh (a * τ)) τ := by
  have h := (HasDerivAt.sinh ((hasDerivAt_id τ).const_mul a)).div_const a
  simp only [id, mul_one, mul_div_assoc, div_self ha] at h
  simpa [rindlerCurve] using h

/-- The space coordinate of the curve has derivative `sinh (a τ)`, for every
`a`: at `a = 0` both sides are `0`. -/
theorem hasDerivAt_rindlerCurve_snd (τ : ℝ) :
    HasDerivAt (fun s => (rindlerCurve a s).2) (Real.sinh (a * τ)) τ := by
  by_cases ha : a = 0
  · subst ha
    rw [rindlerCurve_zero]
    simpa using hasDerivAt_const τ (0 : ℝ)
  · have h := (HasDerivAt.cosh ((hasDerivAt_id τ).const_mul a)).div_const a
    simp only [id, mul_one, mul_div_assoc, div_self ha] at h
    simpa [rindlerCurve] using h

/-- The velocity of the uniformly accelerated curve is `(cosh (a τ), sinh (a τ))`. -/
theorem hasDerivAt_rindlerCurve (ha : a ≠ 0) (τ : ℝ) :
    HasDerivAt (rindlerCurve a) (Real.cosh (a * τ), Real.sinh (a * τ)) τ := by
  have h := (hasDerivAt_rindlerCurve_fst ha τ).prodMk (hasDerivAt_rindlerCurve_snd τ)
  simpa [rindlerCurve] using h

/-- The derivative of the curve, as a function. -/
@[simp]
theorem deriv_rindlerCurve (ha : a ≠ 0) :
    deriv (rindlerCurve a) = fun τ => (Real.cosh (a * τ), Real.sinh (a * τ)) :=
  funext fun τ => (hasDerivAt_rindlerCurve ha τ).deriv

/-- The uniformly accelerated curve is differentiable, for every `a`. -/
theorem differentiable_rindlerCurve : Differentiable ℝ (rindlerCurve a) := by
  by_cases ha : a = 0
  · subst ha
    rw [rindlerCurve_zero]
    exact differentiable_const (0 : ℝ × ℝ)
  · exact fun τ => (hasDerivAt_rindlerCurve ha τ).differentiableAt

/-- **The curve lies on the hyperbola**: its Minkowski square is `1 / a²`. -/
theorem minkowskiForm_rindlerCurve_self (τ : ℝ) :
    minkowskiForm ℝ (rindlerCurve a τ) (rindlerCurve a τ) = 1 / a ^ 2 := by
  have h : (Real.cosh (a * τ)) ^ 2 / a ^ 2 - (Real.sinh (a * τ)) ^ 2 / a ^ 2
      = 1 / a ^ 2 := by
    rw [← sub_div, Real.cosh_sq, add_sub_cancel_left]
  rw [minkowskiForm_apply_self]
  simp only [rindlerCurve_apply, Real.norm_eq_abs, sq_abs, div_pow]
  linear_combination h

/-- **The parameter is proper time**: the velocity has Minkowski square `-1`. -/
theorem minkowskiForm_deriv_rindlerCurve_self (ha : a ≠ 0) (τ : ℝ) :
    minkowskiForm ℝ (deriv (rindlerCurve a) τ) (deriv (rindlerCurve a) τ) = -1 := by
  simp only [deriv_rindlerCurve ha, minkowskiForm_apply_self, Real.norm_eq_abs, sq_abs]
  linear_combination -Real.cosh_sq (a * τ)

/-- The velocity is timelike at every parameter. -/
theorem isTimelike_deriv_rindlerCurve (ha : a ≠ 0) (τ : ℝ) :
    (minkowskiForm ℝ).IsTimelike (deriv (rindlerCurve a) τ) :=
  isTimelike_iff.mpr (by rw [minkowskiForm_deriv_rindlerCurve_self ha τ]; norm_num)

/-- **The velocity is future timelike**: it lies in the time cone of the standard
time vector `(1, 0)` at every parameter. -/
theorem deriv_rindlerCurve_mem_timeCone (ha : a ≠ 0) (τ : ℝ) :
    deriv (rindlerCurve a) τ ∈ (minkowskiForm ℝ).timeCone (1, 0) := by
  rw [mem_timeCone]
  refine ⟨isTimelike_deriv_rindlerCurve ha τ, ?_⟩
  simp only [deriv_rindlerCurve ha, minkowskiForm_apply, inner_zero_left, add_zero, one_mul]
  exact neg_lt_zero.2 (Real.cosh_pos _)

/-- **Unit speed**: `√(-g(γ', γ')) = 1`, so `τ` is a unit-speed
(proper-time) parameter. -/
theorem sqrt_neg_minkowskiForm_deriv_rindlerCurve_self (ha : a ≠ 0) (τ : ℝ) :
    Real.sqrt (-(minkowskiForm ℝ (deriv (rindlerCurve a) τ)
      (deriv (rindlerCurve a) τ))) = 1 := by
  rw [minkowskiForm_deriv_rindlerCurve_self ha τ, neg_neg, Real.sqrt_one]

/-- The acceleration of the uniformly accelerated curve is
`(a sinh (a τ), a cosh (a τ))`. -/
theorem hasDerivAt_deriv_rindlerCurve (ha : a ≠ 0) (τ : ℝ) :
    HasDerivAt (deriv (rindlerCurve a))
      (a * Real.sinh (a * τ), a * Real.cosh (a * τ)) τ := by
  rw [deriv_rindlerCurve ha]
  have h1 : HasDerivAt (fun s => Real.cosh (a * s)) (a * Real.sinh (a * τ)) τ := by
    simpa [mul_comm] using HasDerivAt.cosh ((hasDerivAt_id τ).const_mul a)
  have h2 : HasDerivAt (fun s => Real.sinh (a * s)) (a * Real.cosh (a * τ)) τ := by
    simpa [mul_comm] using HasDerivAt.sinh ((hasDerivAt_id τ).const_mul a)
  exact h1.prodMk h2

/-- The second derivative of the curve, as a function. -/
@[simp]
theorem deriv_deriv_rindlerCurve (ha : a ≠ 0) :
    deriv (deriv (rindlerCurve a))
      = fun τ => (a * Real.sinh (a * τ), a * Real.cosh (a * τ)) :=
  funext fun τ => (hasDerivAt_deriv_rindlerCurve ha τ).deriv

/-- **The proper acceleration has magnitude `|a|`**: the acceleration has
Minkowski square `a²`. The squared form needs no sign hypothesis on `a`. -/
theorem minkowskiForm_deriv_deriv_rindlerCurve_self (τ : ℝ) :
    minkowskiForm ℝ (deriv (deriv (rindlerCurve a)) τ)
      (deriv (deriv (rindlerCurve a)) τ) = a ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    have hd : deriv (rindlerCurve 0) = fun _ => (0 : ℝ × ℝ) := by
      funext s
      rw [rindlerCurve_zero]
      exact (hasDerivAt_const s (0 : ℝ × ℝ)).deriv
    have hd2 : deriv (deriv (rindlerCurve 0)) τ = 0 := by
      rw [hd]
      exact (hasDerivAt_const τ (0 : ℝ × ℝ)).deriv
    rw [hd2]
    simp [minkowskiForm_apply_self]
  · simp only [deriv_deriv_rindlerCurve ha, minkowskiForm_apply_self, Real.norm_eq_abs,
      sq_abs]
    linear_combination a ^ 2 * Real.cosh_sq (a * τ)

/-- Coordinate form of the hyperbola: `x² - t² = 1 / a²`. -/
theorem rindlerCurve_snd_sq_sub_fst_sq (τ : ℝ) :
    (rindlerCurve a τ).2 ^ 2 - (rindlerCurve a τ).1 ^ 2 = 1 / a ^ 2 := by
  have h := minkowskiForm_rindlerCurve_self (a := a) τ
  rw [minkowskiForm_apply_self] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

/-- Coordinate form of unit speed: `t'² - x'² = 1`. -/
theorem deriv_rindlerCurve_fst_sq_sub_snd_sq (ha : a ≠ 0) (τ : ℝ) :
    (deriv (rindlerCurve a) τ).1 ^ 2 - (deriv (rindlerCurve a) τ).2 ^ 2 = 1 := by
  have h := minkowskiForm_deriv_rindlerCurve_self ha τ
  rw [minkowskiForm_apply_self] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

/-- The velocity is future-directed: its time component is positive. -/
theorem deriv_rindlerCurve_fst_pos (ha : a ≠ 0) (τ : ℝ) :
    0 < (deriv (rindlerCurve a) τ).1 := by
  simp only [deriv_rindlerCurve ha]
  exact Real.cosh_pos _

/-- Coordinate form of timelikeness: `x'² < t'²`. -/
theorem deriv_rindlerCurve_snd_sq_lt_fst_sq (ha : a ≠ 0) (τ : ℝ) :
    (deriv (rindlerCurve a) τ).2 ^ 2 < (deriv (rindlerCurve a) τ).1 ^ 2 := by
  have h := deriv_rindlerCurve_fst_sq_sub_snd_sq ha τ
  linarith

/-- Coordinate form of unit speed: `√(t'² - x'²) = 1`. -/
theorem sqrt_deriv_rindlerCurve_fst_sq_sub_snd_sq (ha : a ≠ 0) (τ : ℝ) :
    Real.sqrt ((deriv (rindlerCurve a) τ).1 ^ 2
      - (deriv (rindlerCurve a) τ).2 ^ 2) = 1 := by
  rw [deriv_rindlerCurve_fst_sq_sub_snd_sq ha τ, Real.sqrt_one]

/-- Coordinate form of the acceleration square: `x''² - t''² = a²`. -/
theorem deriv_deriv_rindlerCurve_snd_sq_sub_fst_sq (τ : ℝ) :
    (deriv (deriv (rindlerCurve a)) τ).2 ^ 2
      - (deriv (deriv (rindlerCurve a)) τ).1 ^ 2 = a ^ 2 := by
  have h := minkowskiForm_deriv_deriv_rindlerCurve_self (a := a) τ
  rw [minkowskiForm_apply_self] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

end TauCeti.LorentzianExamples
