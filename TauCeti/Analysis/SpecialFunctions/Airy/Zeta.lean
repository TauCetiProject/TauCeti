/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The Airy coordinate `ζ = (2/3) z^{3/2}`

The asymptotic expansions of the Airy functions on the positive real axis are written in the
variable `ζ = (2/3) x^{3/2}` (DLMF 9.7.1). This file defines it as a function of a real `x` and
records its basic properties. It also gives the principal complex change of variable and its
inverse, used in the Bessel representations of DLMF §9.6.

## Main results

* `Real.airyZeta`: the variable `ζ = (2/3) x^{3/2}`.
* `Real.airyZeta_nonneg`, `Real.airyZeta_pos`: `ζ ≥ 0` at every real `x`, and `ζ > 0` for `x > 0`.
* `Real.hasDerivAt_airyZeta`, `Real.differentiable_airyZeta`, `Real.continuous_airyZeta`:
  `ζ′ = √x`, so `ζ` is differentiable and continuous.
* `Real.tendsto_airyZeta_atTop`: `ζ → ∞` as `x → ∞`.
* `Real.le_airyZeta_add_third`: `x ≤ ζ(x) + 1/3`.
* `Real.ofReal_airyZeta`, `Real.airyZeta_rpow_two_thirds`: the complex cast and real inverse.
* `TauCeti.two_thirds_mul_ofReal_mul_exp_mul_I_cpow_three_halves`: the complex coordinate at
  `x e^{iθ}` is `ζ(x) e^{3iθ/2}`.
* `TauCeti.two_thirds_mul_cpow_three_halves_sq_div_four`: square of the complex coordinate.
* `Complex.norm_two_thirds_mul_cpow_three_halves`: `|ζ| = (2/3) |z|^{3/2}`.
* `Complex.norm_inv_two_thirds_mul_cpow_three_halves_pow`: `|ζ^{-n}| = (3/2)^n |z|^{-3n/2}`.
* `TauCeti.hasDerivAt_two_thirds_mul_cpow_three_halves`: `ζ′ = z^{1/2}` on the slit plane.
* `TauCeti.two_thirds_mul_cpow_three_halves_div_two_cpow`: principal powers of the half coordinate.
* `TauCeti.arg_three_mul_div_two_cpow_two_thirds`: principal phase bounds for the inverse.
* `TauCeti.two_thirds_mul_three_mul_div_two_cpow_two_thirds_cpow_three_halves`: the complex
  inverse identity.

## References

* NIST Digital Library of Mathematical Functions, §§9.6–9.7, <https://dlmf.nist.gov/9.6>.
-/

public section

noncomputable section

open Filter
open scoped Real

namespace TauCeti

/-- `ζ = (2/3) x^{3/2}`, the variable of the asymptotic expansions of the Airy functions on the
positive real axis (DLMF 9.7.1). -/
def _root_.Real.airyZeta (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

/-- The defining expression of `ζ`. -/
theorem _root_.Real.airyZeta_def (x : ℝ) : Real.airyZeta x = 2 / 3 * x ^ (3 / 2 : ℝ) := (rfl)

/-- `ζ(0) = 0`. -/
@[simp]
theorem _root_.Real.airyZeta_zero : Real.airyZeta 0 = 0 := by
  simp [Real.airyZeta_def]

/-- `ζ ≥ 0` at every real `x`; for `x < 0` the real power `x^{3/2}` is `0`. -/
theorem _root_.Real.airyZeta_nonneg (x : ℝ) : 0 ≤ Real.airyZeta x := by
  rw [Real.airyZeta_def]
  rcases le_or_gt 0 x with hx | hx
  · positivity
  · simp [Real.rpow_def_of_neg hx, show (3 / 2 : ℝ) * π = π / 2 + π by ring, Real.cos_add_pi]

/-- `ζ > 0` for `x > 0`. -/
theorem _root_.Real.airyZeta_pos {x : ℝ} (hx : 0 < x) : 0 < Real.airyZeta x := by
  rw [Real.airyZeta_def]
  positivity

/-- `ζ′ = √x` at every real `x`; for `x < 0` both sides are `0`. -/
theorem _root_.Real.hasDerivAt_airyZeta (x : ℝ) : HasDerivAt Real.airyZeta (√x) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num))).const_mul
    (2 / 3 : ℝ)
  have hx : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
  refine h.congr_deriv ?_
  rw [← hx, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

/-- `ζ` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyZeta : Differentiable ℝ Real.airyZeta := fun x =>
  (Real.hasDerivAt_airyZeta x).differentiableAt

/-- `ζ` is continuous. -/
@[fun_prop]
theorem _root_.Real.continuous_airyZeta : Continuous Real.airyZeta :=
  Real.differentiable_airyZeta.continuous

/-- `ζ → ∞` as `x → ∞`. -/
theorem _root_.Real.tendsto_airyZeta_atTop : Tendsto Real.airyZeta atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num)

/-- `x ≤ ζ(x) + 1/3` for every real `x`, with equality at `x = 1`. -/
theorem _root_.Real.le_airyZeta_add_third (x : ℝ) : x ≤ Real.airyZeta x + 1 / 3 := by
  rcases le_or_gt 0 x with hx | hx
  · have h : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
      norm_num
    rw [Real.airyZeta_def, h]
    nlinarith [Real.sq_sqrt hx, mul_nonneg (sq_nonneg (√x - 1))
      (by positivity : 0 ≤ 2 * √x + 1)]
  · linarith [Real.airyZeta_nonneg x]

/-- The real Airy coordinate agrees with its principal complex expression on `[0, ∞)`. -/
@[norm_cast]
theorem _root_.Real.ofReal_airyZeta {x : ℝ} (hx : 0 ≤ x) :
    (Real.airyZeta x : ℂ) = (2 / 3 : ℂ) * (x : ℂ) ^ (3 / 2 : ℂ) := by
  rw [Real.airyZeta_def, Complex.ofReal_mul, Complex.ofReal_cpow hx]
  norm_num

/-- The principal Airy coordinate `(2/3) z^{3/2}` along a ray: at `z = x e^{iθ}` with `x ≥ 0` and
`-π < θ ≤ π` it is `ζ(x) e^{3iθ/2}`. -/
theorem two_thirds_mul_ofReal_mul_exp_mul_I_cpow_three_halves {x θ : ℝ} (hx : 0 ≤ x)
    (hθ : θ ∈ Set.Ioc (-π) π) :
    (2 / 3 : ℂ) * ((x : ℂ) * Complex.exp (θ * Complex.I)) ^ (3 / 2 : ℂ) =
      Real.airyZeta x * Complex.exp (3 * θ / 2 * Complex.I) := by
  rw [ofReal_mul_exp_mul_I_cpow hx hθ, Real.ofReal_airyZeta hx, ← mul_assoc]
  congr 2
  ring

/-- The nonnegative inverse coordinate recovers the original Airy coordinate. -/
theorem _root_.Real.airyZeta_rpow_two_thirds {ζ : ℝ} (hζ : 0 ≤ ζ) :
    Real.airyZeta ((3 * ζ / 2) ^ (2 / 3 : ℝ)) = ζ := by
  have h := Real.rpow_inv_rpow (by positivity : 0 ≤ 3 * ζ / 2)
    (by norm_num : (3 / 2 : ℝ) ≠ 0)
  norm_num at h
  rw [Real.airyZeta_def, h]
  ring

/-- For the principal Airy coordinate `ζ = (2/3) z^{3/2}`, `ζ²/4 = z³/9`, without any
sector restriction. This is the change of variable used in the Bessel and Kummer series. -/
theorem two_thirds_mul_cpow_three_halves_sq_div_four {z : ℂ} :
    ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) ^ 2 / 4 = z ^ 3 / 9 := by
  have h : (z ^ (3 / 2 : ℂ)) ^ 2 = z ^ 3 := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  linear_combination (1 / 9 : ℂ) * h

/-- `|ζ| = (2/3) |z|^{3/2}` for the complex Airy coordinate `ζ = (2/3) z^{3/2}`. -/
theorem _root_.Complex.norm_two_thirds_mul_cpow_three_halves (z : ℂ) :
    ‖(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)‖ = 2 / 3 * ‖z‖ ^ (3 / 2 : ℝ) := by
  rw [norm_mul, ← Complex.norm_cpow_real]
  norm_num

/-- The powers of `ζ⁻¹`, for the complex Airy coordinate `ζ = (2/3) z^{3/2}`, have the moduli
`|ζ^{-n}| = (3/2)^n |z|^{-3n/2}`. -/
theorem _root_.Complex.norm_inv_two_thirds_mul_cpow_three_halves_pow (z : ℂ) (n : ℕ) :
    ‖((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))⁻¹ ^ n‖ = (3 / 2) ^ n * ‖z‖ ^ (-(3 / 2 * n) : ℝ) := by
  rw [norm_pow, norm_inv, Complex.norm_two_thirds_mul_cpow_three_halves, mul_inv, mul_pow,
    Real.rpow_neg (norm_nonneg z), Real.rpow_mul_natCast (norm_nonneg z), inv_pow (‖z‖ ^ _)]
  norm_num

/-- The complex Airy coordinate `ζ = (2/3) z^{3/2}` satisfies `ζ′ = z^{1/2}` on the slit plane. -/
theorem hasDerivAt_two_thirds_mul_cpow_three_halves {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) (z ^ (1 / 2 : ℂ)) z := by
  refine (((hasDerivAt_id z).cpow_const (c := 3 / 2) hz).const_mul (2 / 3 : ℂ)).congr_deriv ?_
  rw [id, show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num]
  ring

/-- For `−2π/3 < arg z ≤ 2π/3`, the half Airy coordinate has principal power
`(ζ/2)^ν = 3^{−ν} z^{3ν/2}`. -/
theorem two_thirds_mul_cpow_three_halves_div_two_cpow {z : ℂ}
    (hz₁ : -(2 * Real.pi / 3) < Complex.arg z)
    (hz₂ : Complex.arg z ≤ 2 * Real.pi / 3) (ν : ℂ) :
    ((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2) ^ ν =
      (3 : ℂ) ^ (-ν) * z ^ (3 / 2 * ν) := by
  have h : (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ) / 2 =
      ((1 / 3 : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc (by norm_num)
    ⟨by linarith, by linarith⟩, Complex.ofReal_div, Complex.ofReal_one,
    one_div, Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    Complex.ofReal_ofNat,
    ← Complex.cpow_neg]
  norm_num

/-- The principal inverse Airy coordinate has phase in `(-2π/3, 2π/3]`, including at zero. -/
theorem arg_three_mul_div_two_cpow_two_thirds {ζ : ℂ} :
    -(2 * Real.pi / 3) < Complex.arg ((3 * ζ / 2) ^ (2 / 3 : ℂ)) ∧
      Complex.arg ((3 * ζ / 2) ^ (2 / 3 : ℂ)) ≤ 2 * Real.pi / 3 := by
  have hphase : Complex.arg (3 * ζ / 2) * (2 / 3) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    constructor <;> linarith [Complex.neg_pi_lt_arg (3 * ζ / 2),
      Complex.arg_le_pi (3 * ζ / 2), Real.pi_pos]
  have harg : Complex.arg ((3 * ζ / 2) ^ (2 / 3 : ℂ)) =
      Complex.arg (3 * ζ / 2) * (2 / 3) := by
    simpa using arg_cpow_of_arg_mul_mem_Ioc hphase
  constructor
  · rw [harg]; linarith [Complex.neg_pi_lt_arg (3 * ζ / 2)]
  · rw [harg]; linarith [Complex.arg_le_pi (3 * ζ / 2)]

/-- The principal inverse Airy coordinate recovers `ζ`, including at zero. -/
@[simp]
theorem two_thirds_mul_three_mul_div_two_cpow_two_thirds_cpow_three_halves {ζ : ℂ} :
    (2 / 3 : ℂ) * ((3 * ζ / 2) ^ (2 / 3 : ℂ)) ^ (3 / 2 : ℂ) = ζ := by
  have hinv := cpow_inv_cpow_of_arg_mem_Ioc (u := 3 * ζ / 2)
    (by norm_num : (0 : ℝ) < 3 / 2)
    ⟨by linarith [Complex.neg_pi_lt_arg (3 * ζ / 2), Real.pi_pos],
      by linarith [Complex.arg_le_pi (3 * ζ / 2), Real.pi_pos]⟩
  norm_num at hinv
  rw [hinv]
  ring

open Complex in
/-- Rotation by `φ = ±2π/3` changes the sign of `ζ = (2/3) z^{3/2}` provided the principal
argument of `z * exp (φ * I)` equals `arg z + φ`. -/
theorem two_thirds_mul_mul_exp_mul_I_cpow_three_halves_eq_neg {φ : ℝ} (hφ : |φ| = 2 * π / 3) {z : ℂ}
    (hz : arg (z * exp (φ * I)) = arg z + φ) :
    (2 / 3 : ℂ) * (z * exp (φ * I)) ^ (3 / 2 : ℂ) = -((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)) := by
  have hexp : exp (φ * I * (3 / 2)) = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hφ with rfl | rfl
    · rw [← exp_pi_mul_I]
      push_cast
      ring_nf
    · rw [← exp_neg_pi_mul_I]
      push_cast
      ring_nf
  rw [mul_exp_mul_I_cpow_of_arg_eq hz, hexp]
  ring

end TauCeti
