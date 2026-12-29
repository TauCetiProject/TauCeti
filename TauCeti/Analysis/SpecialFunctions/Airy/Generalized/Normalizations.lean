/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.RootsOfUnity.TwistedRoot
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Connection
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Bessel.Transformed
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Airy functions: the normalizations of Olver and Smirnov

Let `m = n + 2 ≥ 2`, `p = 1/m` and `c = (m/2)^{2/m}`. Olver's variable is `t = z/c` (DLMF 9.13.14),
and `z = c t` is the argument of `A_n` and `B_n`. Olver's solutions of
`d²w/dt² = ±¼ m² t^{m−2} w` are
`U_m(t) = √(2π) (m/2)^{(m−1)/m} csc(π/m) A_n(c t)`,
`Vbar_m(t) = √π (m/2)^{(m−2)/(2m)} csc(π/m) B_n(c t)` and, with `s = c t`,
`W_m(t) = 2^{(m+2)/(2m)} (2√π)⁻¹ (Γ(p) Γ(1 − p) 𝐅(1 − p; −s^m/m²)
  + Γ(−p) Γ(1 + p) m^{−2p} s 𝐅(1 + p; −s^m/m²))`,
where `𝐅(b; x)` is Mathlib's regularized series. It agrees with `₀F₁(; b; x)/Γ(b)` away from
nonpositive integers `b` and gives its continuation there. Smirnov's solutions of
`w′′ + x^α w = 0` on `x > 0` are
`U₁(x, α) = (α + 2)^{−1/(α+2)} Γ((α + 1)/(α + 2)) x^{1/2} J_{−1/(α+2)}((2/(α + 2)) x^{(α+2)/2})`
and `U₂(x, α) = (α + 2)^{1/(α+2)} Γ((α + 3)/(α + 2)) x^{1/2} J_{1/(α+2)}((2/(α + 2)) x^{(α+2)/2})`.

## Main definitions

* `TauCeti.olverAiryScale`: the scale `c = (m/2)^{2/m}` (DLMF 9.13.14, 9.13.22).
* `TauCeti.olverAiryU`, `TauCeti.olverAiryVBar`, `TauCeti.olverAiryW`: Olver's `U_m`, `Vbar_m` and
  `W_m` (DLMF 9.13.15–9.13.17, 9.13.23–9.13.24); for odd `m`, `U_m` is DLMF's `V_m`.
* `TauCeti.smirnovAiryU1`, `TauCeti.smirnovAiryU2`: Smirnov's `U₁(x, α)` and `U₂(x, α)`
  (DLMF 9.13.20–9.13.21).

## Main results

* `TauCeti.olverAiryU_ode`, `TauCeti.olverAiryVBar_ode`, `TauCeti.olverAiryU_neg_ode`:
  `U_m(t)`, `Vbar_m(t)` and, for even `m`, `U_m(−t)` solve `w′′ = ¼ m² t^{m−2} w` (DLMF 9.13.13).
* `TauCeti.olverAiryU_neg_of_even`: for even `m`, `U_m(−t) = Vbar_m(t)` (DLMF 9.13.16).
* `TauCeti.olverAiryW_ode`, `TauCeti.olverAiryW_neg_ode`: `W_m(t)` and, for even `m`, `W_m(−t)`
  solve `w′′ = −¼ m² t^{m−2} w` (DLMF 9.13.17).
* `TauCeti.olverAiryU_rotation_ode`: for every `j ∈ ℤ`, `t ↦ U_m(t e^{−2jπi/m})` solves
  `w′′ = ¼ m² t^{m−2} w`.
* `Complex.rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow` gives the normalized Bessel series
  used for both Smirnov functions.
* `Complex.differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow` gives
  their common differential equation by restricting DLMF 10.13.3 to the positive real axis.
* `TauCeti.smirnovAiryU1_eq_regularizedHGFun`, `TauCeti.smirnovAiryU2_eq_regularizedHGFun`: for
  `α > −2`, `U₁(x, α) = Γ(1 − 1/(α + 2)) 𝐅(1 − 1/(α + 2); −x^{α+2}/(α + 2)²)` for `x > 0` and
  `U₂(x, α) = Γ(1 + 1/(α + 2)) x 𝐅(1 + 1/(α + 2); −x^{α+2}/(α + 2)²)` for `x ≥ 0`.
* `TauCeti.smirnovAiryU1_ode`, `TauCeti.smirnovAiryU2_ode`: `U₁` and `U₂` solve `w′′ + x^α w = 0`
  on `x > 0`, for every real `α` (DLMF 9.13.19; DLMF states it for `α > −2`, and at `α = −2`
  both functions vanish identically).
* `TauCeti.smirnovAiryU1_eq_olverAiryW_add`, `TauCeti.smirnovAiryU2_eq_olverAiryW_sub`: for even
  `m`, `α = m − 2` and `x = c t`,
  `U₁(x, α) = π^{1/2} (W_m(t) + W_m(−t)) / (2^{(m+2)/(2m)} Γ(1/m))` for `t > 0` and
  `U₂(x, α) = π^{1/2} m^{2/m} (W_m(t) − W_m(−t)) / (2^{(m+2)/(2m)} Γ(−1/m))` for `t ≥ 0`
  (DLMF 9.13.22–9.13.24).

Olver's functions are indexed by `n = m − 2 : ℕ`, allowing `m = 2` in addition to DLMF's
`m ≥ 3`, subject to the parity conditions above. We extend Olver's odd-`m` formula for
`Vbar_m` to even `m` and his even-`m` formula for `W_m` to odd `m`.

## References

* F. W. J. Olver, Connection formulas for second-order differential equations with multiple
  turning points, *SIAM J. Math. Anal.* 8 (1977), 127–154.
* A. D. Smirnov, *Tables of Airy Functions and Special Confluent Hypergeometric Functions*,
  Pergamon Press, 1960.
* NIST Digital Library of Mathematical Functions, §9.13(i), <https://dlmf.nist.gov/9.13>.
* B. Braams, `lean-DLMF`, file `DLMF/Airy/Generalized/OlverSmirnov.lean`,
  <https://github.com/bjbraams/lean-DLMF>: the proofs here are adapted from `olverAiryU_ode`,
  `olverAiry_even_second`, `olverAiryW_ode`, `olverAiry_rotated_solution`, `smirnovAiryU1_ode`,
  `smirnovAiryU2_ode`, `smirnovAiryU1_olver` and `smirnovAiryU2_olver` there.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-! ### Olver's scale and functions -/

/-- Olver's scale `c = (m/2)^{2/m}`, `m = n + 2`: the variable of `A_n` is `z = c t`
(DLMF 9.13.14). -/
def olverAiryScale (n : ℕ) : ℝ := (((n : ℝ) + 2) / 2) ^ (2 / ((n : ℝ) + 2))

/-- The defining formula of `olverAiryScale`. -/
theorem olverAiryScale_def (n : ℕ) :
    olverAiryScale n = (((n : ℝ) + 2) / 2) ^ (2 / ((n : ℝ) + 2)) := (rfl)

/-- Olver's scale is positive. -/
theorem olverAiryScale_pos (n : ℕ) : 0 < olverAiryScale n := by
  rw [olverAiryScale_def]
  positivity

/-- `c^m = m²/4` for Olver's scale `c = (m/2)^{2/m}`. -/
theorem olverAiryScale_pow (n : ℕ) : olverAiryScale n ^ (n + 2) = ((n : ℝ) + 2) ^ 2 / 4 := by
  have h : 2 / ((n : ℝ) + 2) * ((n + 2 : ℕ) : ℝ) = 2 := by
    push_cast
    field_simp
  rw [olverAiryScale_def, ← Real.rpow_mul_natCast (by positivity), h,
    Real.rpow_two, div_pow]
  norm_num

/-- Olver's `U_m(t) = √(2π) (m/2)^{(m−1)/m} csc(π/m) A_n((m/2)^{2/m} t)`, `m = n + 2`
(DLMF 9.13.15); for odd `m` this is DLMF's `V_m`. -/
def olverAiryU (n : ℕ) (t : ℂ) : ℂ :=
  ((√(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) /
    Real.sin (π / ((n : ℝ) + 2)) : ℝ) : ℂ) * generalizedAiryA n (olverAiryScale n * t)

/-- The defining formula of `olverAiryU`. -/
theorem olverAiryU_def (n : ℕ) (t : ℂ) :
    olverAiryU n t =
      ((√(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) /
        Real.sin (π / ((n : ℝ) + 2)) : ℝ) : ℂ) * generalizedAiryA n (olverAiryScale n * t) :=
  (rfl)

/-- Olver's `Vbar_m(t) = √π (m/2)^{(m−2)/(2m)} csc(π/m) B_n((m/2)^{2/m} t)`, `m = n + 2`
(DLMF 9.13.16 for odd `m`), extended to even `m`. The bar does not denote conjugation. -/
def olverAiryVBar (n : ℕ) (t : ℂ) : ℂ :=
  ((√π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * ((n : ℝ) + 2))) /
    Real.sin (π / ((n : ℝ) + 2)) : ℝ) : ℂ) * generalizedAiryB n (olverAiryScale n * t)

/-- The defining formula of `olverAiryVBar`. -/
theorem olverAiryVBar_def (n : ℕ) (t : ℂ) :
    olverAiryVBar n t =
      ((√π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * ((n : ℝ) + 2))) /
        Real.sin (π / ((n : ℝ) + 2)) : ℝ) : ℂ) * generalizedAiryB n (olverAiryScale n * t) :=
  (rfl)

/-- Olver's oscillatory solution: with `m = n + 2`, `p = 1/m` and `s = (m/2)^{2/m} t`,
`W_m(t) = 2^{(m+2)/(2m)} (2√π)⁻¹ (Γ(p) Γ(1 − p) 𝐅(1 − p; −p² s^m)
  + Γ(−p) Γ(1 + p) m^{−2p} s 𝐅(1 + p; −p² s^m))` (DLMF 9.13.17, 9.13.23–9.13.24
for even `m`), extended to odd `m`. -/
def olverAiryW (n : ℕ) (t : ℂ) : ℂ :=
  ((2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π) : ℝ) : ℂ) *
    (((Real.Gamma (generalizedAiryOrder n) * Real.Gamma (1 - generalizedAiryOrder n) : ℝ) : ℂ) *
        regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2))) +
      ((Real.Gamma (-generalizedAiryOrder n) * Real.Gamma (1 + generalizedAiryOrder n) *
          ((n : ℝ) + 2) ^ (-2 * generalizedAiryOrder n) : ℝ) : ℂ) *
        ((olverAiryScale n * t) * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2)))))

/-- The defining formula of `olverAiryW`. -/
theorem olverAiryW_def (n : ℕ) (t : ℂ) :
    olverAiryW n t =
      ((2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π) : ℝ) : ℂ) *
        (((Real.Gamma (generalizedAiryOrder n) * Real.Gamma (1 - generalizedAiryOrder n) : ℝ) :
              ℂ) *
            regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
              (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2))) +
          ((Real.Gamma (-generalizedAiryOrder n) * Real.Gamma (1 + generalizedAiryOrder n) *
              ((n : ℝ) + 2) ^ (-2 * generalizedAiryOrder n) : ℝ) : ℂ) *
            ((olverAiryScale n * t) * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
              (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2))))) :=
  (rfl)

/-- `c^m = m²/4` for Olver's scale `c`, as a complex identity. -/
private theorem ofReal_olverAiryScale_pow (n : ℕ) :
    (olverAiryScale n : ℂ) ^ (n + 2) = ((n : ℂ) + 2) ^ 2 / 4 := by
  rw [← ofReal_pow, olverAiryScale_pow]
  push_cast
  ring

/-- The normalized solution `olverAiryU` is entire. -/
@[fun_prop]
theorem differentiable_olverAiryU (n : ℕ) : Differentiable ℂ (olverAiryU n) := by
  unfold olverAiryU
  have h := differentiable_generalizedAiryA n
  fun_prop

/-- Second derivative of `olverAiryU` in Olver's variable. -/
theorem hasDerivAt_deriv_olverAiryU (n : ℕ) (t : ℂ) :
    HasDerivAt (deriv (olverAiryU n)) (((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryU n t) t := by
  refine ((differentiable_olverAiryU n).deriv t).hasDerivAt.congr_deriv ?_
  suffices deriv^[2] (olverAiryU n) t = _ by
    simpa only [Function.iterate_succ_apply' _ 1, Function.iterate_one] using this
  rw [funext (olverAiryU_def n), generalizedAiry_ode_const_mul_comp_mul_left_scaled
    (κ := 1) (n := n) _ _ t (by rw [one_mul, generalizedAiryA_ode]),
    ofReal_olverAiryScale_pow, one_mul]

/-- **DLMF 9.13.13**: Olver's `U_m` solves `w′′ = ¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryU_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryU n) t = ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryU n t :=
  (hasDerivAt_deriv_olverAiryU n t).deriv

/-- The normalized solution `olverAiryVBar` is entire. -/
@[fun_prop]
theorem differentiable_olverAiryVBar (n : ℕ) : Differentiable ℂ (olverAiryVBar n) := by
  unfold olverAiryVBar
  have h := differentiable_generalizedAiryB n
  fun_prop

/-- Second derivative of `olverAiryVBar` in Olver's variable. -/
theorem hasDerivAt_deriv_olverAiryVBar (n : ℕ) (t : ℂ) :
    HasDerivAt (deriv (olverAiryVBar n)) (((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryVBar n t) t := by
  refine ((differentiable_olverAiryVBar n).deriv t).hasDerivAt.congr_deriv ?_
  suffices deriv^[2] (olverAiryVBar n) t = _ by
    simpa only [Function.iterate_succ_apply' _ 1, Function.iterate_one] using this
  rw [funext (olverAiryVBar_def n), generalizedAiry_ode_const_mul_comp_mul_left_scaled
    (κ := 1) (n := n) _ _ t (by rw [one_mul, generalizedAiryB_ode]),
    ofReal_olverAiryScale_pow, one_mul]

/-- **DLMF 9.13.13**: Olver's `Vbar_m` solves `w′′ = ¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryVBar_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryVBar n) t = ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryVBar n t :=
  (hasDerivAt_deriv_olverAiryVBar n t).deriv

/-- **DLMF 9.13.13**: for even `m = n + 2`, `t ↦ U_m(−t)` solves `w′′ = ¼ m² t^{m−2} w`. -/
theorem olverAiryU_neg_ode {n : ℕ} (hn : Even n) (t : ℂ) :
    deriv^[2] (fun t => olverAiryU n (-t)) t =
      ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryU n (-t) := by
  have h := generalizedAiry_ode_comp_mul_left_scaled (-1) t (olverAiryU_ode n _)
  simp only [neg_one_mul, (hn.add even_two).neg_one_pow, mul_one] at h
  exact h

/-- For every `j ∈ ℤ`, the rotated function `t ↦ U_m(t e^{−2jπi/m})`, `m = n + 2`, solves
`w′′ = ¼ m² t^{m−2} w` (DLMF 9.13.13); every `m`-th root of unity is of this form. -/
theorem olverAiryU_rotation_ode (n : ℕ) (j : ℤ) (t : ℂ) :
    deriv^[2] (fun t => olverAiryU n (t * exp (-(2 * j * π * I) / ((n : ℂ) + 2)))) t =
      ((n : ℂ) + 2) ^ 2 / 4 * t ^ n *
        olverAiryU n (t * exp (-(2 * j * π * I) / ((n : ℂ) + 2))) := by
  -- `e^{−2jπi/m} = ω^{−j}` with `ω = e^{2πip}`, an `m`-th root of unity.
  have hω : exp (-(2 * j * π * I) / ((n : ℂ) + 2)) =
      exp (2 * (generalizedAiryOrder n * π * I)) ^ (-j) := by
    rw [← exp_intCast_mul, generalizedAiryOrder_def]
    push_cast
    field_simp
  simp only [mul_comm _ (exp _)]
  rw [generalizedAiry_ode_comp_mul_left_scaled _ t (olverAiryU_ode n _), hω,
    exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow, mul_one]

/-- **DLMF 9.13.16**: for even `m = n + 2`, `U_m(−t) = Vbar_m(t)`. -/
theorem olverAiryU_neg_of_even {n : ℕ} (hn : Even n) (t : ℂ) :
    olverAiryU n (-t) = olverAiryVBar n t := by
  have hp : 0 ≤ generalizedAiryOrder n := (generalizedAiryOrder_pos n).le
  -- `√(2π) (m/2)^{(m−1)/m} √p = √π (m/2)^{(m−2)/(2m)}`, from `(m−1)/m = (m−2)/(2m) + 1/2`.
  have key : √(2 * π) * (((n : ℝ) + 2) / 2) ^ (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
      √(generalizedAiryOrder n) =
        √π * (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * ((n : ℝ) + 2))) := by
    have he : ((n : ℝ) + 1) / ((n : ℝ) + 2) = (n : ℝ) / (2 * ((n : ℝ) + 2)) + 1 / 2 := by
      field_simp
      ring
    have hs : √(2 * π) * √(((n : ℝ) + 2) / 2) * √(generalizedAiryOrder n) = √π := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        generalizedAiryOrder_def]
      congr 1
      field_simp
    rw [he, Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow]
    linear_combination (((n : ℝ) + 2) / 2) ^ ((n : ℝ) / (2 * ((n : ℝ) + 2))) * hs
  rw [olverAiryU_def, olverAiryVBar_def, mul_neg, generalizedAiryA_neg_of_even hn,
    ← ofReal_sqrt_eq_cpow hp, ← mul_assoc, ← ofReal_mul]
  congr 2
  rw [div_mul_eq_mul_div, key]

/-- The normalized solution `olverAiryW` is entire. -/
@[fun_prop]
theorem differentiable_olverAiryW (n : ℕ) : Differentiable ℂ (olverAiryW n) := by
  unfold olverAiryW
  have h (b : ℂ) : Differentiable ℂ (regularizedHGFun 0 {b}) :=
    differentiable_regularizedHGFun_of_card_le (by simp)
  apply Differentiable.const_mul
  apply Differentiable.add
  · exact ((h _).comp (by fun_prop)).const_mul _
  · apply Differentiable.const_mul
    exact Differentiable.mul (by fun_prop) ((h _).comp (by fun_prop))

/-- Second derivative of `olverAiryW` in Olver's variable. -/
theorem hasDerivAt_deriv_olverAiryW (n : ℕ) (t : ℂ) :
    HasDerivAt (deriv (olverAiryW n)) (-(((n : ℂ) + 2) ^ 2 / 4) * t ^ n * olverAiryW n t) t := by
  refine ((differentiable_olverAiryW n).deriv t).hasDerivAt.congr_deriv ?_
  suffices deriv^[2] (olverAiryW n) t = _ by
    simpa only [Function.iterate_succ_apply' _ 1, Function.iterate_one] using this
  set p : ℂ := (generalizedAiryOrder n : ℂ)
  set ζ : ℂ := exp (π * I * (1 : ℕ) / (n + 2 : ℕ))
  have hζ : ζ ^ (n + 2) = -1 :=
    (exp_pi_mul_I_mul_div_pow 1 (n := n + 2) (by omega)).trans (pow_one _)
  set C : ℂ := ((2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π) : ℝ) : ℂ)
  set a : ℂ := ((Real.Gamma (generalizedAiryOrder n) *
    Real.Gamma (1 - generalizedAiryOrder n) : ℝ) : ℂ)
  set b : ℂ := ((Real.Gamma (-generalizedAiryOrder n) * Real.Gamma (1 + generalizedAiryOrder n) *
    ((n : ℝ) + 2) ^ (-2 * generalizedAiryOrder n) : ℝ) : ℂ)
  -- `W_m(t) = F(ζ c t)` for a combination `F` of the two series, since `ζ^m = −1`.
  set F : ℂ → ℂ := fun z => (C * a) * regularizedHGFun 0 {1 - p} (p ^ 2 * z ^ (n + 2)) +
    (C * b * ζ⁻¹) * (z * regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))) with hF
  have hW : olverAiryW n = fun t => F ((ζ * olverAiryScale n) * t) := by
    funext t
    have hζ0 : ζ ≠ 0 := exp_ne_zero _
    rw [olverAiryW_def, hF]
    beta_reduce
    rw [mul_assoc ζ, mul_pow ζ, hζ, neg_one_mul, mul_neg]
    simp only [C, a, b, p]
    field_simp
  have hode : ∀ z, deriv^[2] F z = 1 * z ^ n * F z := fun z => by
    rw [one_mul]
    exact generalizedAiry_combination_ode n (C * a) (C * b * ζ⁻¹) z
  rw [hW, generalizedAiry_ode_comp_mul_left_scaled _ t (hode _), mul_pow, hζ,
    ofReal_olverAiryScale_pow]
  ring

/-- **DLMF 9.13.17**: Olver's `W_m` solves `w′′ = −¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryW_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryW n) t = -(((n : ℂ) + 2) ^ 2 / 4) * t ^ n * olverAiryW n t :=
  (hasDerivAt_deriv_olverAiryW n t).deriv

/-- **DLMF 9.13.17**: for even `m = n + 2`, `t ↦ W_m(−t)` solves `w′′ = −¼ m² t^{m−2} w`. -/
theorem olverAiryW_neg_ode {n : ℕ} (hn : Even n) (t : ℂ) :
    deriv^[2] (fun t => olverAiryW n (-t)) t =
      -(((n : ℂ) + 2) ^ 2 / 4) * t ^ n * olverAiryW n (-t) := by
  have h := generalizedAiry_ode_comp_mul_left_scaled (-1) t (olverAiryW_ode n _)
  simp only [neg_one_mul, (hn.add even_two).neg_one_pow, mul_one] at h
  exact h

end TauCeti

/-! ### Bessel formulas for Smirnov's functions -/

namespace Complex

open Filter Topology

/-- For `m, x > 0` and real `ν, K`, Smirnov's prefactor cancels the inverse power of `m`,
giving `m^ν K √x J_ν((2/m) x^{m/2}) = K x^{(1+mν)/2} 𝐅(ν + 1; −x^m/m²)`. -/
theorem rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow
    {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (ν K : ℝ) :
    ((m ^ ν * K * √x : ℝ) : ℂ) * besselJ ν ((2 / m * x ^ (m / 2) : ℝ) : ℂ) =
      (K : ℂ) * ((x : ℂ) ^ ((1 + (m : ℂ) * ν) / 2) *
        regularizedHGFun 0 {(ν : ℂ) + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ))) := by
  rw [ofReal_mul _ √x, mul_assoc, sqrt_mul_besselJ_two_div_mul_rpow hx, ofReal_mul,
    ofReal_cpow hm.le]
  calc
    _ = ((m : ℂ) ^ (ν : ℂ) * ((m⁻¹ : ℝ) : ℂ) ^ (ν : ℂ)) *
        (K * ((x : ℂ) ^ ((1 + (m : ℂ) * ν) / 2) *
          regularizedHGFun 0 {(ν : ℂ) + 1} (-((x ^ m / m ^ 2 : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [TauCeti.ofReal_cpow_mul_ofReal_inv_cpow hm, one_mul]

/-- Choose the sign of the Bessel argument so it stays on the positive real axis.
For negative `m`, absorb the rotation into the constant factor. -/
private theorem exists_pos_besselJ_factor {m : ℝ} (hm : m ≠ 0) (ν : ℂ) :
    ∃ (l : ℝ) (c : ℂ), l ^ 2 = 1 ∧ 0 < 2 * l / m ∧ ∀ u : ℝ, 0 < u →
      besselJ ν ((2 / m * u : ℝ) : ℂ) = c * besselJ ν ((2 * l / m * u : ℝ) : ℂ) := by
  rcases hm.lt_or_gt with h | h
  · have hp : 0 < 2 * (-1) / m := div_pos_of_neg_of_neg (by norm_num) h
    refine ⟨-1, exp (ν * π * I), by norm_num, hp, fun u hu => ?_⟩
    rw [← besselJ_neg_of_arg_nonpos ν (arg_ofReal_of_nonneg (mul_pos hp hu).le).le,
      ← ofReal_neg]
    ring_nf
  · exact ⟨1, 1, one_pow _, by positivity, fun u _ => by simp⟩

/-- For `m = α + 2 ≠ 0` and `ν = ±1/m`, any function `f` agreeing near `x` with
`K √t J_ν((2/m) t^(m/2))` is differentiable and satisfies `f′′(x) = −x^α f(x)` for `x > 0`
(DLMF 10.13.3).
This includes negative Bessel arguments when `m < 0`. At `m = 0` we require `K = 0`. -/
theorem differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow
    {f : ℝ → ℂ} {α x : ℝ} (hx : 0 < x) (K ν : ℝ)
    (hν : ν ^ 2 = ((α + 2)⁻¹) ^ 2) (hK : α + 2 = 0 → K = 0)
    (hf : f =ᶠ[𝓝 x] fun t => ((K * √t : ℝ) : ℂ) *
      besselJ ν ((2 / (α + 2) * t ^ ((α + 2) / 2) : ℝ) : ℂ)) :
    DifferentiableAt ℝ f x ∧ HasDerivAt (deriv f) (-((x ^ α : ℝ) : ℂ) * f x) x := by
  rcases eq_or_ne (α + 2) 0 with hm | hm
  · have h0 : f =ᶠ[𝓝 x] (fun _ => 0) := by
      simpa only [hK hm, zero_mul, ofReal_zero] using hf
    rw [h0.eq_of_nhds, mul_zero]
    refine ⟨((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h0).differentiableAt, ?_⟩
    apply (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    exact h0.deriv.trans (Eventually.of_forall fun t => deriv_const t (0 : ℂ))
  obtain ⟨l, c, hl, hp, hc⟩ := exists_pos_besselJ_factor hm ν
  let p : ℂ := ↑(α + 2 : ℝ)
  let g (z : ℂ) := 2 * l / p * z ^ (p / 2)
  let F (z : ℂ) := z ^ (1 / 2 : ℂ) * besselJ ν (g z)
  have hg (t : ℝ) (ht : 0 < t) :
      g t = ((2 * l / (α + 2) * t ^ ((α + 2) / 2) : ℝ) : ℂ) := by
    simp only [g, p, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_cpow ht.le]
  -- Identify the real solution locally so both derivatives transfer.
  have he : f =ᶠ[𝓝 x] fun t : ℝ => (K * c) * F t := by
    filter_upwards [Ioi_mem_nhds hx, hf] with t ht hft
    rw [hft, hc _ (Real.rpow_pos_of_pos ht _), ofReal_mul, ofReal_sqrt_eq_cpow (le_of_lt ht)]
    simp only [F, hg t ht]
    ring
  have hz := ofReal_mem_slitPlane.mpr hx
  have harg : g x ∈ slitPlane := by
    rw [hg x hx]
    exact ofReal_mem_slitPlane.mpr (mul_pos hp (Real.rpow_pos_of_pos hx _))
  have hF : AnalyticAt ℂ F x :=
    (analyticAt_id.cpow analyticAt_const hz).mul
      ((analyticAt_besselJ ν harg).comp
        (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)))
  -- Both signs of the order give the same squared coefficient in Bessel’s equation.
  have hode : deriv (deriv F) x + (l : ℂ) ^ 2 * (x : ℂ) ^ (p - 2) * F x = 0 := by
    refine cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode isOpen_slitPlane
      (C := besselJ ν)
      (fun u hu => (analyticAt_besselJ ν hu).differentiableAt.differentiableWithinAt)
      (ofReal_ne_zero.mpr hm) ?_ l hz harg
    intro u hu
    rw [one_div, ← ofReal_inv, ← ofReal_pow, ← hν, ofReal_pow]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using besselJ_ode ν hu
  rw [← ofReal_pow, hl, ofReal_one, one_mul, show p - 2 = α by simp [p],
    ← ofReal_cpow hx.le] at hode
  obtain ⟨h₁, h₂⟩ := hF.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
  refine ⟨((h₁.const_mul _).congr_of_eventuallyEq he).differentiableAt, ?_⟩
  rw [he.eq_of_nhds, ← mul_left_comm, ← neg_mul_eq_neg_mul, ← eq_neg_of_add_eq_zero_left hode]
  apply (h₂.const_mul _).congr_of_eventuallyEq
  exact he.deriv.trans (Filter.EventuallyEq.of_eq (deriv_const_mul_field' _))

end Complex

namespace TauCeti

/-! ### Smirnov's functions -/

/-- Smirnov's
`U₁(x, α) = (α + 2)^{−1/(α+2)} Γ((α + 1)/(α + 2)) x^{1/2} J_{−1/(α+2)}((2/(α + 2)) x^{(α+2)/2})`
(DLMF 9.13.20), with real powers; it is of interest for `x > 0`. -/
def smirnovAiryU1 (α x : ℝ) : ℂ :=
  (((α + 2) ^ (-(α + 2)⁻¹) * Real.Gamma ((α + 1) / (α + 2)) * √x : ℝ) : ℂ) *
    besselJ ((-(α + 2)⁻¹ : ℝ) : ℂ) ((2 / (α + 2) * x ^ ((α + 2) / 2) : ℝ) : ℂ)

/-- The defining formula of `smirnovAiryU1`. -/
theorem smirnovAiryU1_def (α x : ℝ) :
    smirnovAiryU1 α x =
      (((α + 2) ^ (-(α + 2)⁻¹) * Real.Gamma ((α + 1) / (α + 2)) * √x : ℝ) : ℂ) *
        besselJ ((-(α + 2)⁻¹ : ℝ) : ℂ) ((2 / (α + 2) * x ^ ((α + 2) / 2) : ℝ) : ℂ) :=
  (rfl)

/-- Smirnov's
`U₂(x, α) = (α + 2)^{1/(α+2)} Γ((α + 3)/(α + 2)) x^{1/2} J_{1/(α+2)}((2/(α + 2)) x^{(α+2)/2})`
(DLMF 9.13.21), with real powers; it is of interest for `x > 0`. -/
def smirnovAiryU2 (α x : ℝ) : ℂ :=
  (((α + 2) ^ (α + 2)⁻¹ * Real.Gamma ((α + 3) / (α + 2)) * √x : ℝ) : ℂ) *
    besselJ (((α + 2)⁻¹ : ℝ) : ℂ) ((2 / (α + 2) * x ^ ((α + 2) / 2) : ℝ) : ℂ)

/-- The defining formula of `smirnovAiryU2`. -/
theorem smirnovAiryU2_def (α x : ℝ) :
    smirnovAiryU2 α x =
      (((α + 2) ^ (α + 2)⁻¹ * Real.Gamma ((α + 3) / (α + 2)) * √x : ℝ) : ℂ) *
        besselJ (((α + 2)⁻¹ : ℝ) : ℂ) ((2 / (α + 2) * x ^ ((α + 2) / 2) : ℝ) : ℂ) :=
  (rfl)

/-- **Series form of Smirnov's `U₁`**: for `α > −2` and `x > 0`,
`U₁(x, α) = Γ(1 − 1/(α + 2)) 𝐅(1 − 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
theorem smirnovAiryU1_eq_regularizedHGFun {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    smirnovAiryU1 α x = (Real.Gamma (1 - (α + 2)⁻¹) : ℂ) *
      regularizedHGFun 0 {1 - (((α + 2)⁻¹ : ℝ) : ℂ)}
        (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ)) := by
  have hm : 0 < α + 2 := by linarith
  rw [smirnovAiryU1_def, rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow hm hx,
    show (1 + ((α + 2 : ℝ) : ℂ) * ((-(α + 2)⁻¹ : ℝ) : ℂ)) / 2 = 0 by
      norm_cast
      field_simp
      ring, cpow_zero,
    show ((-(α + 2)⁻¹ : ℝ) : ℂ) + 1 = 1 - (((α + 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    one_mul,
    show (α + 1) / (α + 2) = 1 - (α + 2)⁻¹ by field_simp; ring]

/-- **Series form of Smirnov's `U₂`**: for `α > −2` and `x ≥ 0`,
`U₂(x, α) = Γ(1 + 1/(α + 2)) x 𝐅(1 + 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
theorem smirnovAiryU2_eq_regularizedHGFun {α x : ℝ} (hα : -2 < α) (hx : 0 ≤ x) :
    smirnovAiryU2 α x = (Real.Gamma (1 + (α + 2)⁻¹) : ℂ) *
      ((x : ℂ) * regularizedHGFun 0 {1 + (((α + 2)⁻¹ : ℝ) : ℂ)}
        (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ))) := by
  have hm : 0 < α + 2 := by linarith
  rcases hx.eq_or_lt with rfl | hx
  · simp [smirnovAiryU2_def]
  rw [smirnovAiryU2_def, rpow_mul_mul_sqrt_mul_besselJ_two_div_mul_rpow hm hx,
    show (1 + ((α + 2 : ℝ) : ℂ) * (((α + 2)⁻¹ : ℝ) : ℂ)) / 2 = 1 by
      norm_cast
      field_simp
      ring, cpow_one,
    add_comm (((α + 2)⁻¹ : ℝ) : ℂ),
    show (α + 3) / (α + 2) = 1 + (α + 2)⁻¹ by field_simp; ring]

private theorem smirnovAiryU1_derivatives (α : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (smirnovAiryU1 α) x ∧
      HasDerivAt (deriv (smirnovAiryU1 α)) (-((x ^ α : ℝ) : ℂ) * smirnovAiryU1 α x) x := by
  refine differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow
    hx _ _ (neg_sq _) ?_ (Filter.Eventually.of_forall (smirnovAiryU1_def α))
  intro h
  simp [h]

/-- Smirnov's `smirnovAiryU1` is differentiable on the positive real axis. -/
theorem differentiableAt_smirnovAiryU1 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (smirnovAiryU1 α) x :=
  (smirnovAiryU1_derivatives α hx).1

/-- Second derivative of `smirnovAiryU1` on the positive real axis. -/
theorem hasDerivAt_deriv_smirnovAiryU1 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (smirnovAiryU1 α)) (-((x ^ α : ℝ) : ℂ) * smirnovAiryU1 α x) x :=
  (smirnovAiryU1_derivatives α hx).2

/-- **DLMF 9.13.19**: Smirnov's `U₁(x, α)` solves `w′′ + x^α w = 0` on `x > 0`, for every real
`α` (DLMF takes `α > −2`; at `α = −2` the function vanishes identically). -/
theorem smirnovAiryU1_ode (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv^[2] (smirnovAiryU1 α) x = -((x ^ α : ℝ) : ℂ) * smirnovAiryU1 α x :=
  (hasDerivAt_deriv_smirnovAiryU1 α hx).deriv

private theorem smirnovAiryU2_derivatives (α : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (smirnovAiryU2 α) x ∧
      HasDerivAt (deriv (smirnovAiryU2 α)) (-((x ^ α : ℝ) : ℂ) * smirnovAiryU2 α x) x := by
  refine differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow
    hx _ _ rfl ?_ (Filter.Eventually.of_forall (smirnovAiryU2_def α))
  intro h
  simp [h]

/-- Smirnov's `smirnovAiryU2` is differentiable on the positive real axis. -/
theorem differentiableAt_smirnovAiryU2 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (smirnovAiryU2 α) x :=
  (smirnovAiryU2_derivatives α hx).1

/-- Second derivative of `smirnovAiryU2` on the positive real axis. -/
theorem hasDerivAt_deriv_smirnovAiryU2 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (smirnovAiryU2 α)) (-((x ^ α : ℝ) : ℂ) * smirnovAiryU2 α x) x :=
  (smirnovAiryU2_derivatives α hx).2

/-- **DLMF 9.13.19**: Smirnov's `U₂(x, α)` solves `w′′ + x^α w = 0` on `x > 0`, for every real
`α` (DLMF takes `α > −2`; at `α = −2` the function vanishes identically). -/
theorem smirnovAiryU2_ode (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv^[2] (smirnovAiryU2 α) x = -((x ^ α : ℝ) : ℂ) * smirnovAiryU2 α x :=
  (hasDerivAt_deriv_smirnovAiryU2 α hx).deriv

/-! ### Smirnov's functions through Olver's `W_m` -/

/-- For even `m = n + 2`, `W_m(t) + W_m(−t)` is twice the even part of `W_m`. -/
private theorem olverAiryW_add_neg {n : ℕ} (hn : Even n) (t : ℂ) :
    olverAiryW n t + olverAiryW n (-t) =
      2 * ((2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π) : ℝ) : ℂ) *
        ((Real.Gamma (generalizedAiryOrder n) * Real.Gamma (1 - generalizedAiryOrder n) : ℝ) :
          ℂ) * regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
            (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2))) := by
  rw [olverAiryW_def, olverAiryW_def, mul_neg, (hn.add even_two).neg_pow]
  ring

/-- For even `m = n + 2`, `W_m(t) − W_m(−t)` is twice the odd part of `W_m`. -/
private theorem olverAiryW_sub_neg {n : ℕ} (hn : Even n) (t : ℂ) :
    olverAiryW n t - olverAiryW n (-t) =
      2 * ((2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π) : ℝ) : ℂ) *
        ((Real.Gamma (-generalizedAiryOrder n) * Real.Gamma (1 + generalizedAiryOrder n) *
          ((n : ℝ) + 2) ^ (-2 * generalizedAiryOrder n) : ℝ) : ℂ) *
        ((olverAiryScale n * t) * regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          (-((generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2)))) := by
  rw [olverAiryW_def, olverAiryW_def, mul_neg, (hn.add even_two).neg_pow]
  ring

/-- The parameter and the argument of Smirnov's series at `α = m − 2`, `x = c t`, are those of
Olver's `W_m`. -/
private theorem smirnov_olver_args (n : ℕ) (t : ℝ) :
    ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) = generalizedAiryOrder n ∧
      ((((olverAiryScale n * t) ^ ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ 2 : ℝ)) : ℂ) =
        (generalizedAiryOrder n : ℂ) ^ 2 * (olverAiryScale n * t) ^ (n + 2) := by
  have hn : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  refine ⟨by rw [generalizedAiryOrder_def, one_div], ?_⟩
  rw [hn, Real.rpow_natCast, ← hn, generalizedAiryOrder_def]
  push_cast
  field_simp

/-- **DLMF 9.13.23**: for even `m = n + 2`, `α = m − 2`, `x = (m/2)^{2/m} t` (DLMF 9.13.22) and
`t > 0`, `U₁(x, α) = π^{1/2} (W_m(t) + W_m(−t)) / (2^{(m+2)/(2m)} Γ(1/m))`. -/
theorem smirnovAiryU1_eq_olverAiryW_add {n : ℕ} (hn : Even n) {t : ℝ} (ht : 0 < t) :
    smirnovAiryU1 n (olverAiryScale n * t) =
      ((√π / (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) * Real.Gamma (generalizedAiryOrder n)) :
        ℝ) : ℂ) * (olverAiryW n t + olverAiryW n (-t)) := by
  have hx : 0 < olverAiryScale n * t := mul_pos (olverAiryScale_pos n) ht
  have hΓ := (Real.Gamma_pos_of_pos (generalizedAiryOrder_pos n)).ne'
  have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
  obtain ⟨hp, harg⟩ := smirnov_olver_args n t
  rw [smirnovAiryU1_eq_regularizedHGFun (by linarith [n.cast_nonneg (α := ℝ)]) hx, hp, harg,
    olverAiryW_add_neg hn, ← one_div, ← generalizedAiryOrder_def]
  have key : √π / (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) *
      Real.Gamma (generalizedAiryOrder n)) *
      (2 * (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π)) *
        (Real.Gamma (generalizedAiryOrder n) * Real.Gamma (1 - generalizedAiryOrder n))) =
      Real.Gamma (1 - generalizedAiryOrder n) := by
    field_simp
  generalize regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)} _ = F
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  linear_combination (-F) * key'

/-- **DLMF 9.13.24**: for even `m = n + 2`, `α = m − 2`, `x = (m/2)^{2/m} t` (DLMF 9.13.22) and
`t ≥ 0`, `U₂(x, α) = π^{1/2} m^{2/m} (W_m(t) − W_m(−t)) / (2^{(m+2)/(2m)} Γ(−1/m))`. -/
theorem smirnovAiryU2_eq_olverAiryW_sub {n : ℕ} (hn : Even n) {t : ℝ} (ht : 0 ≤ t) :
    smirnovAiryU2 n (olverAiryScale n * t) =
      ((√π * ((n : ℝ) + 2) ^ (2 * generalizedAiryOrder n) /
        (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) * Real.Gamma (-generalizedAiryOrder n)) :
          ℝ) : ℂ) * (olverAiryW n t - olverAiryW n (-t)) := by
  have hx : 0 ≤ olverAiryScale n * t := mul_nonneg (olverAiryScale_pos n).le ht
  have hp0 := generalizedAiryOrder_pos n
  have hp1 := generalizedAiryOrder_lt_one n
  have hΓ : Real.Gamma (-generalizedAiryOrder n) ≠ 0 :=
    Real.Gamma_ne_zero (Real.ne_neg_natCast_of_neg_one_lt_of_ne_zero
      (neg_lt_neg hp1) (neg_ne_zero.mpr hp0.ne'))
  have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hm := (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    (2 * generalizedAiryOrder n)).ne'
  obtain ⟨hp, harg⟩ := smirnov_olver_args n t
  rw [smirnovAiryU2_eq_regularizedHGFun (by linarith [n.cast_nonneg (α := ℝ)]) hx, hp, harg,
    olverAiryW_sub_neg hn, ← one_div, ← generalizedAiryOrder_def, neg_mul,
    Real.rpow_neg (by positivity), ofReal_mul]
  have key : √π * ((n : ℝ) + 2) ^ (2 * generalizedAiryOrder n) /
      (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) * Real.Gamma (-generalizedAiryOrder n)) *
      (2 * (2 ^ (((n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) / (2 * √π)) *
        (Real.Gamma (-generalizedAiryOrder n) * Real.Gamma (1 + generalizedAiryOrder n) *
          (((n : ℝ) + 2) ^ (2 * generalizedAiryOrder n))⁻¹)) =
      Real.Gamma (1 + generalizedAiryOrder n) := by
    field_simp
  generalize regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)} _ = F
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  linear_combination (-(olverAiryScale n : ℂ) * t * F) * key'

end TauCeti
