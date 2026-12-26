/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Connection
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative

/-!
# Generalized Airy functions: the normalizations of Olver and Smirnov

Let `m = n + 2 ≥ 2`, `p = 1/m` and `c = (m/2)^{2/m}`, so that `z = c t` is Olver's variable
(DLMF 9.13.14). Olver's solutions of `d²w/dt² = ±¼ m² t^{m−2} w` are
`U_m(t) = √(2π) (m/2)^{(m−1)/m} csc(π/m) A_n(c t)`,
`Vbar_m(t) = √π (m/2)^{(m−2)/(2m)} csc(π/m) B_n(c t)` and, with `s = c t`,
`W_m(t) = 2^{(m+2)/(2m)} (2√π)⁻¹ (Γ(p) Γ(1 − p) 𝐅(1 − p; −s^m/m²)
  + Γ(−p) Γ(1 + p) m^{−2p} s 𝐅(1 + p; −s^m/m²))`,
where `𝐅(b; x) = ₀F₁(; b; x)/Γ(b)` is Mathlib's regularized series. Smirnov's solutions of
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

All functions are indexed by `n = m − 2 : ℕ`, so every statement holds for all `m ≥ 2`; DLMF
takes `m ≥ 3`.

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

open Complex Filter Topology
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
  rw [olverAiryScale_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), h,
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
(DLMF 9.13.15); the bar is not complex conjugation. -/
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
  + Γ(−p) Γ(1 + p) m^{−2p} s 𝐅(1 + p; −p² s^m))` (DLMF 9.13.17, 9.13.23–9.13.24). -/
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

/-- **DLMF 9.13.13**: Olver's `U_m` solves `w′′ = ¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryU_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryU n) t = ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryU n t := by
  rw [funext (olverAiryU_def n), generalizedAiry_ode_const_mul_comp_mul_left (κ := 1)
    (fun z => by rw [one_mul, generalizedAiryA_ode]), ofReal_olverAiryScale_pow, one_mul]

/-- **DLMF 9.13.13**: Olver's `Vbar_m` solves `w′′ = ¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryVBar_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryVBar n) t = ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryVBar n t := by
  rw [funext (olverAiryVBar_def n), generalizedAiry_ode_const_mul_comp_mul_left (κ := 1)
    (fun z => by rw [one_mul, generalizedAiryB_ode]), ofReal_olverAiryScale_pow, one_mul]

/-- **DLMF 9.13.13**: for even `m = n + 2`, `t ↦ U_m(−t)` solves `w′′ = ¼ m² t^{m−2} w`. -/
theorem olverAiryU_neg_ode {n : ℕ} (hn : Even n) (t : ℂ) :
    deriv^[2] (fun t => olverAiryU n (-t)) t =
      ((n : ℂ) + 2) ^ 2 / 4 * t ^ n * olverAiryU n (-t) := by
  have h := generalizedAiry_ode_comp_mul_left_scaled (olverAiryU_ode n) (-1) t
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
  rw [generalizedAiry_ode_comp_mul_left_scaled (olverAiryU_ode n), hω,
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

/-- **DLMF 9.13.17**: Olver's `W_m` solves `w′′ = −¼ m² t^{m−2} w`, `m = n + 2`. -/
theorem olverAiryW_ode (n : ℕ) (t : ℂ) :
    deriv^[2] (olverAiryW n) t = -(((n : ℂ) + 2) ^ 2 / 4) * t ^ n * olverAiryW n t := by
  set p : ℂ := (generalizedAiryOrder n : ℂ)
  set ζ : ℂ := exp (p * π * I)
  have hζ : ζ ^ (n + 2) = -1 := exp_generalizedAiryOrder_mul_pi_mul_I_pow n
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
  rw [hW, generalizedAiry_ode_comp_mul_left_scaled hode, mul_pow, hζ, ofReal_olverAiryScale_pow]
  ring

/-- **DLMF 9.13.17**: for even `m = n + 2`, `t ↦ W_m(−t)` solves `w′′ = −¼ m² t^{m−2} w`. -/
theorem olverAiryW_neg_ode {n : ℕ} (hn : Even n) (t : ℂ) :
    deriv^[2] (fun t => olverAiryW n (-t)) t =
      -(((n : ℂ) + 2) ^ 2 / 4) * t ^ n * olverAiryW n (-t) := by
  have h := generalizedAiry_ode_comp_mul_left_scaled (olverAiryW_ode n) (-1) t
  simp only [neg_one_mul, (hn.add even_two).neg_one_pow, mul_one] at h
  exact h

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

/-- For `x > 0`, `U₁(x, α)` is a constant multiple of `𝐅(1 − 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
private theorem smirnovAiryU1_eq_mul (α : ℝ) {x : ℝ} (hx : 0 < x) :
    smirnovAiryU1 α x =
      (((α + 2) ^ (-(α + 2)⁻¹) * Real.Gamma ((α + 1) / (α + 2)) : ℝ) : ℂ) *
        (((α + 2)⁻¹ : ℝ) : ℂ) ^ ((-(α + 2)⁻¹ : ℝ) : ℂ) *
          regularizedHGFun 0 {1 - (((α + 2)⁻¹ : ℝ) : ℂ)}
            (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ)) := by
  rcases eq_or_ne (α + 2) 0 with hα | hα
  · rw [smirnovAiryU1_def, hα, div_zero, Real.Gamma_zero]
    simp
  rw [smirnovAiryU1_def, ofReal_mul _ √x, mul_assoc, sqrt_mul_besselJ_two_div_mul_rpow hx,
    show (1 + (α + 2) * -(α + 2)⁻¹) / 2 = 0 by field_simp; ring, Real.rpow_zero, ofReal_one,
    show ((-(α + 2)⁻¹ : ℝ) : ℂ) + 1 = 1 - (((α + 2)⁻¹ : ℝ) : ℂ) by push_cast; ring]
  ring

/-- For `x ≥ 0`, `U₂(x, α)` is a constant multiple of
`x 𝐅(1 + 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
private theorem smirnovAiryU2_eq_mul (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    smirnovAiryU2 α x =
      (((α + 2) ^ (α + 2)⁻¹ * Real.Gamma ((α + 3) / (α + 2)) : ℝ) : ℂ) *
        (((α + 2)⁻¹ : ℝ) : ℂ) ^ (((α + 2)⁻¹ : ℝ) : ℂ) *
          ((x : ℂ) * regularizedHGFun 0 {1 + (((α + 2)⁻¹ : ℝ) : ℂ)}
            (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ))) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [smirnovAiryU2_def]
  rcases eq_or_ne (α + 2) 0 with hα | hα
  · rw [smirnovAiryU2_def, hα, div_zero, Real.Gamma_zero]
    simp
  rw [smirnovAiryU2_def, ofReal_mul _ √x, mul_assoc, sqrt_mul_besselJ_two_div_mul_rpow hx,
    show (1 + (α + 2) * (α + 2)⁻¹) / 2 = 1 by field_simp; ring, Real.rpow_one,
    add_comm (((α + 2)⁻¹ : ℝ) : ℂ)]
  ring

/-- **Series form of Smirnov's `U₁`**: for `α > −2` and `x > 0`,
`U₁(x, α) = Γ(1 − 1/(α + 2)) 𝐅(1 − 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
theorem smirnovAiryU1_eq_regularizedHGFun {α x : ℝ} (hα : -2 < α) (hx : 0 < x) :
    smirnovAiryU1 α x = (Real.Gamma (1 - (α + 2)⁻¹) : ℂ) *
      regularizedHGFun 0 {1 - (((α + 2)⁻¹ : ℝ) : ℂ)}
        (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ)) := by
  have hm : 0 < α + 2 := by linarith
  rw [smirnovAiryU1_eq_mul α hx, ← ofReal_cpow (inv_nonneg.2 hm.le), ← ofReal_mul,
    Real.inv_rpow hm.le, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne', one_mul,
    show (α + 1) / (α + 2) = 1 - (α + 2)⁻¹ by field_simp; ring]

/-- **Series form of Smirnov's `U₂`**: for `α > −2` and `x ≥ 0`,
`U₂(x, α) = Γ(1 + 1/(α + 2)) x 𝐅(1 + 1/(α + 2); −x^{α+2}/(α + 2)²)`. -/
theorem smirnovAiryU2_eq_regularizedHGFun {α x : ℝ} (hα : -2 < α) (hx : 0 ≤ x) :
    smirnovAiryU2 α x = (Real.Gamma (1 + (α + 2)⁻¹) : ℂ) *
      ((x : ℂ) * regularizedHGFun 0 {1 + (((α + 2)⁻¹ : ℝ) : ℂ)}
        (-((x ^ (α + 2) / (α + 2) ^ 2 : ℝ) : ℂ))) := by
  have hm : 0 < α + 2 := by linarith
  rw [smirnovAiryU2_eq_mul α hx, ← ofReal_cpow (inv_nonneg.2 hm.le), ← ofReal_mul,
    Real.inv_rpow hm.le, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm _).ne', one_mul,
    show (α + 3) / (α + 2) = 1 + (α + 2)⁻¹ by field_simp; ring]

/-- The even solution `Y(t) = 𝐅(1 − 1/m; −t^m/m²)` satisfies `Y′′ = −t^{m−2} Y` at `t ≠ 0`, in
the form of the derivative of `Y′`. -/
private theorem hasDerivAt_smirnov_even {m : ℝ} (hm : m ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => -((t ^ (m - 1) / m : ℝ) : ℂ) *
        regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (-((t ^ (m - 2) : ℝ) : ℂ) *
        regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (m - 1) / m) ((m - 1) * t ^ (m - 1 - 1) / m) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const _
  refine (h1.ofReal_comp.neg.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht)).congr_deriv ?_
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 - ((m⁻¹ : ℝ) : ℂ))
    (-((t ^ m / m ^ 2 : ℝ) : ℂ))
  have e : t ^ (m - 1) * t ^ (m - 1) = t ^ (m - 2) * t ^ m := by
    rw [show m - 2 = m - 1 - 1 by ring, Real.rpow_sub_one ht (m - 1), Real.rpow_sub_one ht m]
    field_simp
  have ec : ((t ^ (m - 1) : ℝ) : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) =
      ((t ^ (m - 2) : ℝ) : ℂ) * ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e
  dsimp only [Pi.neg_apply]
  rw [hc, show 1 - ((m⁻¹ : ℝ) : ℂ) + 1 + 1 = 1 - ((m⁻¹ : ℝ) : ℂ) + 2 by ring,
    show m - 1 - 1 = m - 2 by ring]
  generalize regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  generalize regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 2} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = B
  push_cast
  field_simp
  linear_combination B * ec

/-- The derivative of the odd solution `Y(t) = t 𝐅(1 + 1/m; −t^m/m²)` at `t ≠ 0`. -/
private theorem hasDerivAt_smirnov_odd (m : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => (t : ℂ) *
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) -
        ((t ^ m / m : ℝ) : ℂ) *
          regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ))) t := by
  refine ((hasDerivAt_id t).ofReal_comp.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht)).congr_deriv ?_
  have e : t * t ^ (m - 1) = t ^ m := by
    rw [mul_comm, ← Real.rpow_add_one ht]
    ring_nf
  have ec : (t : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) = ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  simp only [id]
  push_cast
  linear_combination (-A / m) * ec

/-- The odd solution `Y(t) = t 𝐅(1 + 1/m; −t^m/m²)` satisfies `Y′′ = −t^{m−2} Y` at `t ≠ 0`, in
the form of the derivative of `Y′`. -/
private theorem hasDerivAt_deriv_smirnov_odd {m : ℝ} (hm : m ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ =>
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) -
          ((t ^ m / m : ℝ) : ℂ) *
            regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (-((t ^ (m - 2) : ℝ) : ℂ) * ((t : ℂ) *
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ m / m) (m * t ^ (m - 1) / m) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const _
  refine ((hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht).sub (h1.ofReal_comp.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht))).congr_deriv ?_
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 + ((m⁻¹ : ℝ) : ℂ))
    (-((t ^ m / m ^ 2 : ℝ) : ℂ))
  have e : t ^ (m - 2) * t = t ^ (m - 1) := by
    rw [← Real.rpow_add_one ht]
    ring_nf
  have ec : ((t ^ (m - 2) : ℝ) : ℂ) * (t : ℂ) = ((t ^ (m - 1) : ℝ) : ℂ) := by exact_mod_cast e
  rw [hc, show 1 + ((m⁻¹ : ℝ) : ℂ) + 1 + 1 = 1 + ((m⁻¹ : ℝ) : ℂ) + 2 by ring]
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 2} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = B
  push_cast
  field_simp
  linear_combination ((m : ℂ) * ((m : ℂ) + 1) * A - ((t ^ m : ℝ) : ℂ) * B) * ec

/-- **DLMF 9.13.19**: Smirnov's `U₁(x, α)` solves `w′′ + x^α w = 0` on `x > 0`, for every real
`α` (DLMF takes `α > −2`; at `α = −2` the function vanishes identically). -/
theorem smirnovAiryU1_ode (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv^[2] (smirnovAiryU1 α) x = -((x ^ α : ℝ) : ℂ) * smirnovAiryU1 α x := by
  rcases eq_or_ne (α + 2) 0 with hα | hα
  · have h0 : smirnovAiryU1 α = 0 := funext fun x => by
      rw [smirnovAiryU1_def, hα, div_zero, Real.Gamma_zero]
      simp
    simp [h0]
  rw [Function.iterate_succ_apply', Function.iterate_one,
    deriv_deriv_eq_const_mul_of_hasDerivAt
      (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => smirnovAiryU1_eq_mul α ht)
      (eventually_of_mem (Ioi_mem_nhds hx) fun t ht =>
        hasDerivAt_regularizedHGFun_neg_rpow_div_sq _ _ (ne_of_gt ht))
      (hasDerivAt_smirnov_even hα hx.ne'), smirnovAiryU1_eq_mul α hx,
    show α + 2 - 2 = α by ring]
  ring

/-- **DLMF 9.13.19**: Smirnov's `U₂(x, α)` solves `w′′ + x^α w = 0` on `x > 0`, for every real
`α` (DLMF takes `α > −2`; at `α = −2` the function vanishes identically). -/
theorem smirnovAiryU2_ode (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv^[2] (smirnovAiryU2 α) x = -((x ^ α : ℝ) : ℂ) * smirnovAiryU2 α x := by
  rcases eq_or_ne (α + 2) 0 with hα | hα
  · have h0 : smirnovAiryU2 α = 0 := funext fun x => by
      rw [smirnovAiryU2_def, hα, div_zero, Real.Gamma_zero]
      simp
    simp [h0]
  rw [Function.iterate_succ_apply', Function.iterate_one,
    deriv_deriv_eq_const_mul_of_hasDerivAt
      (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => smirnovAiryU2_eq_mul α (le_of_lt ht))
      (eventually_of_mem (Ioi_mem_nhds hx) fun t ht => hasDerivAt_smirnov_odd _ (ne_of_gt ht))
      (hasDerivAt_deriv_smirnov_odd hα hx.ne'), smirnovAiryU2_eq_mul α hx.le,
    show α + 2 - 2 = α by ring]
  ring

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
  have hΓ : Real.Gamma (-generalizedAiryOrder n) ≠ 0 := by
    refine Real.Gamma_ne_zero fun k hk => ?_
    rcases k with _ | k
    · simp only [CharP.cast_eq_zero, neg_zero, neg_eq_zero] at hk
      exact hp0.ne' hk
    · push_cast at hk
      linarith [k.cast_nonneg (α := ℝ)]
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
