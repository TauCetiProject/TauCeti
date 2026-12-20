/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The one-dimensional standing-wave profile of the focusing NLS

For `ω > 0` and `α > 0`, the function

`Q_ω(x) = (ω(α + 2)/2)^{1/α} cosh(α√ω x/2)^{-2/α}`

(`TauCeti.NLS.sechProfile ω α`) is the positive even solution of the one-dimensional stationary
equation `-Q'' + ωQ = Q^{α+1}` of the focusing nonlinear Schrödinger equation
`i∂ₜu + ∂ₓ²u + |u|^α u = 0`. This file proves that it solves the equation and computes its mass
`∫ Q_ω² = ω^{2/α - 1/2} (2/α) ((α + 2)/2)^{2/α} Β(1/2, 2/α)`.

## Main definitions

* `TauCeti.NLS.sechProfile ω α`: the profile `Q_ω` for the power `α`.

## Main statements

* `TauCeti.NLS.hasDerivAt_sechProfile`: `Q_ω′(x) = -√ω tanh(α√ω x/2) Q_ω(x)`.
* `TauCeti.NLS.hasDerivAt_deriv_sechProfile`: `Q_ω'' = ωQ_ω - Q_ω^{α+1}`.
* `TauCeti.integral_cosh_rpow_neg`: `∫ cosh(t)^{-p} dt = Β(1/2, p/2)` for `p > 0`.
* `TauCeti.NLS.integral_sechProfile_sq`: the mass of `Q_ω`.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10, AMS,
  2003, Theorem 8.1.6, p. 259, and its proof, pp. 260–261.
* H. Berestycki, P.-L. Lions, *Nonlinear scalar field equations, I. Existence of a ground state*,
  Arch. Rational Mech. Anal. 82 (1983), 313–345, Theorem 5, pp. 335–336.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Real

/-- **The integral of a power of `sech`.** For `p > 0`, `∫ cosh(t)^{-p} dt = Β(1/2, p/2)`. The
substitution `s = sinh t` turns the integrand into `(1 + s²)^{-(p + 1)/2}`. -/
theorem integral_cosh_rpow_neg {p : ℝ} (hp : 0 < p) :
    ∫ t : ℝ, cosh t ^ (-p) = beta (1 / 2) (p / 2) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_sinh t).hasDerivWithinAt) sinh_injective.injOn
    (fun s : ℝ ↦ (1 + s ^ 2) ^ (-((p + 1) / 2)))
  rw [Set.image_univ, sinh_surjective.range_eq, setIntegral_univ, setIntegral_univ,
    integral_one_add_sq_rpow (by linarith)] at h
  rw [show p / 2 = (p + 1) / 2 - 1 / 2 by ring, h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hc := cosh_pos t
  simp only [smul_eq_mul]
  rw [abs_of_pos hc, ← cosh_sq', ← rpow_natCast, ← rpow_mul hc.le,
    show ((2 : ℕ) : ℝ) * -((p + 1) / 2) = -p - 1 by push_cast; ring, rpow_sub hc, rpow_one]
  field_simp

namespace NLS

/-- The one-dimensional standing-wave profile
`Q_ω(x) = (ω(α + 2)/2)^{1/α} cosh(α√ω x/2)^{-2/α}` of the focusing nonlinear Schrödinger
equation with power `α`. For `ω > 0` and `α > 0` it is positive and solves
`-Q'' + ωQ = Q^{α+1}` (`TauCeti.NLS.hasDerivAt_deriv_sechProfile`). -/
noncomputable def sechProfile (ω α : ℝ) (x : ℝ) : ℝ :=
  (ω * (α + 2) / 2) ^ (1 / α) * cosh (α * √ω * x / 2) ^ (-(2 / α))

variable {ω α : ℝ}

/-- The profile is positive for `ω > 0` and `α > -2`. -/
theorem sechProfile_pos (hω : 0 < ω) (hα : -2 < α) (x : ℝ) : 0 < sechProfile ω α x := by
  unfold sechProfile
  have : 0 < α + 2 := by linarith
  have : 0 < ω * (α + 2) / 2 := by positivity
  exact mul_pos (rpow_pos_of_pos this _) (rpow_pos_of_pos (cosh_pos _) _)

/-- The power `Q_ω^α = (ω(α + 2)/2) cosh(α√ω x/2)^{-2}` of the profile, for `ω ≥ 0`, `α ≠ 0`
and `α ≥ -2`. -/
theorem sechProfile_rpow (hω : 0 ≤ ω) (hα0 : α ≠ 0) (hα : -2 ≤ α) (x : ℝ) :
    sechProfile ω α x ^ α = ω * (α + 2) / 2 / cosh (α * √ω * x / 2) ^ 2 := by
  have : 0 ≤ α + 2 := by linarith
  have hA : 0 ≤ ω * (α + 2) / 2 := by positivity
  have hc := cosh_pos (α * √ω * x / 2)
  rw [sechProfile, mul_rpow (rpow_nonneg hA _) (rpow_nonneg hc.le _), ← rpow_mul hA,
    ← rpow_mul hc.le, one_div_mul_cancel hα0, rpow_one,
    show -(2 / α) * α = -(2 : ℕ) by field_simp; norm_num, rpow_neg hc.le, rpow_natCast]
  ring

/-- The profile is even. -/
theorem sechProfile_neg (ω α x : ℝ) : sechProfile ω α (-x) = sechProfile ω α x := by
  simp [sechProfile, mul_neg, neg_div, cosh_neg]

/-- The derivative of the profile: `Q_ω′(x) = -√ω tanh(α√ω x/2) Q_ω(x)`. -/
theorem hasDerivAt_sechProfile (ω α x : ℝ) :
    HasDerivAt (sechProfile ω α) (-√ω * tanh (α * √ω * x / 2) * sechProfile ω α x) x := by
  rcases eq_or_ne α 0 with rfl | hα
  · have h : sechProfile ω 0 = fun _ ↦ 1 := funext fun y ↦ by simp [sechProfile]
    simpa [h] using hasDerivAt_const x (1 : ℝ)
  have hc := cosh_pos (α * √ω * x / 2)
  have h := ((((hasDerivAt_id x).const_mul (α * √ω)).div_const 2).cosh.rpow_const
    (p := -(2 / α)) (Or.inl hc.ne')).const_mul ((ω * (α + 2) / 2) ^ (1 / α))
  convert h using 1
  · funext y
    simp [sechProfile]
  simp only [sechProfile, id_eq, mul_one, tanh_eq_sinh_div_cosh, rpow_sub_one hc.ne']
  field_simp

/-- **The stationary equation.** For `ω > 0`, `α ≠ 0` and `α > -2`, the profile solves
`Q_ω'' = ωQ_ω - Q_ω^{α+1}`, that is `-Q_ω'' + ωQ_ω = Q_ω^{α+1}`. The case of the nonlinear
Schrödinger equation is `α > 0`. -/
theorem hasDerivAt_deriv_sechProfile (hω : 0 < ω) (hα0 : α ≠ 0) (hα : -2 < α) (x : ℝ) :
    HasDerivAt (deriv (sechProfile ω α))
      (ω * sechProfile ω α x - sechProfile ω α x ^ (α + 1)) x := by
  have hD : deriv (sechProfile ω α) =
      fun y ↦ -√ω * tanh (α * √ω * y / 2) * sechProfile ω α y :=
    funext fun y ↦ (hasDerivAt_sechProfile ω α y).deriv
  rw [hD]
  have h := (((hasDerivAt_tanh _).comp x (((hasDerivAt_id x).const_mul (α * √ω)).div_const
    2)).const_mul (-√ω)).mul (hasDerivAt_sechProfile ω α x)
  convert h using 1
  · funext y
    simp
  rw [rpow_add_one (sechProfile_pos hω hα x).ne', sechProfile_rpow hω.le hα0 hα.le]
  simp only [Function.comp_apply, id_eq, mul_one]
  have hc := cosh_pos (α * √ω * x / 2)
  set t := tanh (α * √ω * x / 2)
  set c := cosh (α * √ω * x / 2)
  set S := sechProfile ω α x
  have ht : t ^ 2 * c ^ 2 = c ^ 2 - 1 := by
    rw [← mul_pow, tanh_mul_cosh, cosh_sq']
    ring
  have hs := sq_sqrt hω.le
  field_simp
  rw [hs]
  linear_combination (-2 * ω * S) * ht

/-- **The mass of the profile.** For `ω > 0` and `α > 0`,
`∫ Q_ω² = ω^{2/α - 1/2} (2/α) ((α + 2)/2)^{2/α} Β(1/2, 2/α)`. -/
theorem integral_sechProfile_sq (hω : 0 < ω) (hα : 0 < α) :
    ∫ x, sechProfile ω α x ^ 2 =
      ω ^ (2 / α - 1 / 2) * (2 / α) * ((α + 2) / 2) ^ (2 / α) * beta (1 / 2) (2 / α) := by
  have hP : 0 ≤ (α + 2) / 2 := by positivity
  have hk : 0 < α * √ω / 2 := by positivity
  have hsq (x : ℝ) : sechProfile ω α x ^ 2 =
      (ω ^ (2 / α) * ((α + 2) / 2) ^ (2 / α)) * cosh (α * √ω / 2 * x) ^ (-(4 / α)) := by
    have hc := cosh_pos (α * √ω * x / 2)
    rw [sechProfile, mul_pow, ← rpow_natCast, ← rpow_natCast (_ ^ _), ← rpow_mul (by positivity),
      ← rpow_mul hc.le, show ω * (α + 2) / 2 = ω * ((α + 2) / 2) by ring,
      mul_rpow hω.le hP, show α * √ω * x / 2 = α * √ω / 2 * x by ring]
    rw [show 1 / α * ((2 : ℕ) : ℝ) = 2 / α by push_cast; ring,
      show -(2 / α) * ((2 : ℕ) : ℝ) = -(4 / α) by push_cast; ring]
  simp_rw [hsq]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ cosh t ^ (-(4 / α))),
    integral_cosh_rpow_neg (by positivity), show 4 / α / 2 = 2 / α by ring, smul_eq_mul,
    abs_of_pos (inv_pos.2 hk), rpow_sub hω, sqrt_eq_rpow]
  field_simp

end NLS

end TauCeti
