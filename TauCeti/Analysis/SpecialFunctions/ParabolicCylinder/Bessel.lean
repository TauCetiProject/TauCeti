/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SecondTransformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Weber's equation with parameter zero and Bessel functions

At `a = 0` and for `x > 0`, the solutions of the oscillatory Weber equation `w'' + (x²/4 − a) w = 0`
are `√x` times the linear combinations of the Bessel functions `J_{±1/4}(x²/4)`, and those of
Weber's equation `w'' = (x²/4 + a) w` are `√x` times the linear combinations of the modified Bessel
functions `I_{±1/4}(x²/4)`. The latter are expressed here through the regularized `₀F₁`. Write
`𝐅(b, z) = Complex.regularizedHGFun 0 {b} z = ∑ zⁿ / (n! Γ(b + n))` for this function, so that
`J_ν(z) = (z/2)^ν 𝐅(ν + 1, −z²/4)`.

Kummer's second transformation gives the even and odd solutions of Weber's equation as

`u₁(0, z) = Γ(¾) 𝐅(¾, z⁴/64)`, `u₂(0, z) = Γ(5/4) z 𝐅(5/4, z⁴/64)`

for every complex `z`. Rotating by `e^{iπ/4}`, which changes the sign of `z⁴`, and inserting the
initial values `W(0, 0) = √(π/2) / Γ(¾)` and `W′(0, 0) = −Γ(¾) / √(2π)`, one finds

`W(0, x) = √(π/2) 𝐅(¾, −x⁴/64) − (√π/4) x 𝐅(5/4, −x⁴/64)`,
`W′(0, x) = −√(π/2) (x³/16) 𝐅(7/4, −x⁴/64) − √π 𝐅(¼, −x⁴/64)`

for every real `x`. For `x > 0` these are the Bessel function forms

`W(0, ±x) = 2^{−5/4} √(πx) (J_{−1/4}(x²/4) ∓ J_{1/4}(x²/4))`,
`(d/dx) W(0, ±x) = −2^{−9/4} x √(πx) (J_{3/4}(x²/4) ± J_{−3/4}(x²/4))`

(DLMF 12.14.13–12.14.14).

## Main results

* `TauCeti.parabolicCylinderEven_zero_left`, `TauCeti.parabolicCylinderOdd_zero_left`: `u₁(0, z)`
  and `u₂(0, z)` through `𝐅`, for complex `z`.
* `Real.parabolicCylinderWZero_zero`, `Real.parabolicCylinderWDerivZero_zero`: the initial values
  `W(0, 0)` and `W′(0, 0)`.
* `Real.ofReal_parabolicCylinderW_zero_left`, `Real.ofReal_deriv_parabolicCylinderW_zero_left`:
  `W(0, x)` and `W′(0, x)` through `𝐅`, for every real `x`.
* `Real.parabolicCylinderW_zero_left`: `W(0, ±x)` through `J_{±1/4}` (DLMF 12.14.13).
* `Real.deriv_parabolicCylinderW_zero_left`: the derivatives of `x ↦ W(0, ±x)` through `J_{±3/4}`
  (DLMF 12.14.14).

## References

* *NIST Digital Library of Mathematical Functions*, [§12.14(vii)](https://dlmf.nist.gov/12.14.vii)
  and [13.6.9](https://dlmf.nist.gov/13.6.E9).
-/

public section

noncomputable section

open Complex

open scoped Real

namespace TauCeti

/-- **The even solution of Weber's equation at `a = 0`**: `u₁(0, z) = Γ(¾) 𝐅(¾, z⁴/64)`. -/
theorem parabolicCylinderEven_zero_left (z : ℂ) :
    parabolicCylinderEven 0 z = Gamma (3 / 4) * regularizedHGFun 0 {3 / 4} (z ^ 4 / 64) := by
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h := exp_neg_mul_kummer_two_mul (a := 1 / 4) (ne_neg_natCast_of_re_pos (by norm_num))
    (z ^ 2 / 4)
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num,
    show 2 * (z ^ 2 / 4) = z ^ 2 / 2 by ring,
    show (z ^ 2 / 4) ^ 2 / 4 = z ^ 4 / 64 by ring] at h
  rw [parabolicCylinderEven_def, zero_div, zero_add, neg_div, mul_left_comm, h]
  field_simp

/-- **The odd solution of Weber's equation at `a = 0`**: `u₂(0, z) = Γ(5/4) z 𝐅(5/4, z⁴/64)`. -/
theorem parabolicCylinderOdd_zero_left (z : ℂ) :
    parabolicCylinderOdd 0 z =
      Gamma (5 / 4) * (z * regularizedHGFun 0 {5 / 4} (z ^ 4 / 64)) := by
  have hΓ : Gamma (3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h := exp_neg_mul_kummer_two_mul (a := 3 / 4) (ne_neg_natCast_of_re_pos (by norm_num))
    (z ^ 2 / 4)
  rw [show (2 : ℂ) * (3 / 4) = 3 / 2 by norm_num, show (3 / 4 : ℂ) + 1 / 2 = 5 / 4 by norm_num,
    show 2 * (z ^ 2 / 4) = z ^ 2 / 2 by ring,
    show (z ^ 2 / 4) ^ 2 / 4 = z ^ 4 / 64 by ring] at h
  rw [parabolicCylinderOdd_def, zero_div, zero_add, neg_div, mul_assoc, mul_left_comm (cexp _), h]
  field_simp

end TauCeti

namespace Real

open TauCeti

/-! ### The initial values at `a = 0` -/

/-- **The initial value `W(0, 0) = √(π/2) / Γ(¾)`** (DLMF 12.14.1 at `a = 0`). -/
@[simp]
theorem parabolicCylinderWZero_zero :
    parabolicCylinderWZero 0 = √(π / 2) / Real.Gamma (3 / 4) := by
  have h2 : ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 * √2 = 1 / 2 := by
    rw [← Real.rpow_mul_natCast zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    norm_num
  have hn : ‖Complex.Gamma (1 / 4 + I * (0 : ℝ) / 2) / Complex.Gamma (3 / 4 + I * (0 : ℝ) / 2)‖ =
      Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
    have h : Complex.Gamma (1 / 4 + I * (0 : ℝ) / 2) / Complex.Gamma (3 / 4 + I * (0 : ℝ) / 2) =
        ((Real.Gamma (1 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
      simp [← Complex.Gamma_ofReal]
    rw [h, Complex.norm_of_nonneg (by positivity)]
  -- both sides are positive, so it suffices to compare squares
  refine (pow_left_inj₀ (parabolicCylinderWZero_pos 0).le (by positivity) two_ne_zero).1 ?_
  rw [parabolicCylinderWZero_def, hn, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  generalize (2 : ℝ) ^ (-3 / 4 : ℝ) = c at h2
  field_simp
  linear_combination 2 * c ^ 2 * Real.Gamma_one_fourth_mul_Gamma_three_fourths + 2 * π * h2

/-- **The initial value `W′(0, 0) = −Γ(¾) / √(2π)`** (DLMF 12.14.2 at `a = 0`). -/
@[simp]
theorem parabolicCylinderWDerivZero_zero :
    parabolicCylinderWDerivZero 0 = -(Real.Gamma (3 / 4) / √(2 * π)) := by
  have h₃ : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h := parabolicCylinderWZero_mul_parabolicCylinderWDerivZero 0
  have hs' : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [parabolicCylinderWZero_zero] at h
  rw [hs']
  field_simp at h ⊢
  linear_combination h

/-! ### `W(0, x)` for every real `x` -/

/-- **`W(0, x)` through `₀F₁`**: `W(0, x) = √(π/2) 𝐅(¾, −x⁴/64) − (√π/4) x 𝐅(5/4, −x⁴/64)` for every
real `x`. -/
theorem ofReal_parabolicCylinderW_zero_left (x : ℝ) :
    (parabolicCylinderW 0 x : ℂ) =
      √(π / 2) * regularizedHGFun 0 {3 / 4} (-(x : ℂ) ^ 4 / 64) -
        √π / 4 * (x * regularizedHGFun 0 {5 / 4} (-(x : ℂ) ^ 4 / 64)) := by
  have h₃ : Complex.Gamma (3 / 4) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have h₅ : Complex.Gamma (5 / 4) = 1 / 4 * Complex.Gamma (1 / 4) := by
    rw [← Complex.Gamma_add_one _ (by norm_num)]
    norm_num
  have hG₃ : ((Real.Gamma (3 / 4) : ℝ) : ℂ) = Complex.Gamma (3 / 4) := by
    simp [← Complex.Gamma_ofReal]
  have hG : Complex.Gamma (1 / 4) * Complex.Gamma (3 / 4) = √π * √(2 * π) := by
    have h : ((Real.Gamma (1 / 4) * Real.Gamma (3 / 4) : ℝ) : ℂ) = ((√π * √(2 * π) : ℝ) : ℂ) := by
      rw [Real.Gamma_one_fourth_mul_Gamma_three_fourths, mul_comm 2 π, Real.sqrt_mul pi_pos.le,
        ← mul_assoc, Real.mul_self_sqrt pi_pos.le]
    simpa [← Complex.Gamma_ofReal] using h
  have hs : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [ofReal_parabolicCylinderW, ofReal_zero, mul_zero, neg_zero, parabolicCylinderEven_zero_left,
    parabolicCylinderOdd_zero_left, mul_pow, exp_pi_mul_I_div_four_pow_four, neg_one_mul,
    parabolicCylinderWZero_zero, parabolicCylinderWDerivZero_zero, h₅, ofReal_div, ofReal_neg,
    ofReal_div, hG₃]
  generalize regularizedHGFun 0 {3 / 4} (-(x : ℂ) ^ 4 / 64) = F
  generalize regularizedHGFun 0 {5 / 4} (-(x : ℂ) ^ 4 / 64) = G
  generalize √(2 * π) = c at hs hG ⊢
  field_simp
  linear_combination (-(√π * c : ℂ) * x * G) *
      exp_neg_pi_mul_I_div_four_mul_exp_pi_mul_I_div_four -
    x * cexp (-(π * I / 4)) * cexp (π * I / 4) * G * hG

/-- **`W′(0, x)` through `₀F₁`**: `W′(0, x) = −(√(π/2) (x³/16) 𝐅(7/4, −x⁴/64) + √π 𝐅(¼, −x⁴/64))`
for every real `x`. -/
theorem ofReal_deriv_parabolicCylinderW_zero_left (x : ℝ) :
    ((deriv (parabolicCylinderW 0) x : ℝ) : ℂ) =
      -(√(π / 2) * (x ^ 3 / 16 * regularizedHGFun 0 {7 / 4} (-(x : ℂ) ^ 4 / 64)) +
        √π * regularizedHGFun 0 {1 / 4} (-(x : ℂ) ^ 4 / 64)) := by
  -- the derivative of `𝐅(b, −z⁴/64)`
  have hF (b : ℂ) : HasDerivAt (fun z : ℂ => regularizedHGFun 0 {b} (-z ^ 4 / 64))
      (regularizedHGFun 0 {b + 1} (-(x : ℂ) ^ 4 / 64) * (-(x : ℂ) ^ 3 / 16)) x :=
    (hasDerivAt_regularizedHGFun_zero_singleton b _).comp (x : ℂ)
      ((((hasDerivAt_id (x : ℂ)).pow 4).neg.div_const 64).congr_deriv (by simp; ring))
  have hW : HasDerivAt (fun t : ℝ => (parabolicCylinderW 0 t : ℂ))
      ((deriv (parabolicCylinderW 0) x : ℝ) : ℂ) x :=
    ((contDiff_parabolicCylinderW 0 (n := 1)).differentiable one_ne_zero x).hasDerivAt.ofReal_comp
  have h := (((hF (3 / 4)).const_mul (√(π / 2) : ℂ)).sub
    (((hasDerivAt_id (x : ℂ)).mul (hF (5 / 4))).const_mul (√π / 4 : ℂ))).comp_ofReal
  rw [hW.unique (h.congr_of_eventuallyEq
    (.of_forall fun t => ofReal_parabolicCylinderW_zero_left t))]
  -- the contiguous relation `𝐅(¼) = ¼ 𝐅(5/4) + t 𝐅(9/4)`
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 / 4) (-(x : ℂ) ^ 4 / 64)
  rw [show (1 / 4 : ℂ) + 1 = 5 / 4 by norm_num, show (1 / 4 : ℂ) + 2 = 9 / 4 by norm_num] at hc
  rw [show (3 / 4 : ℂ) + 1 = 7 / 4 by norm_num, show (5 / 4 : ℂ) + 1 = 9 / 4 by norm_num]
  simp only [id]
  linear_combination √π * hc

/-! ### The Bessel function forms -/

/-- `2^s √(πx) J_ν(x²/4) = √π 2^{s−3ν} x^{½+2ν} 𝐅(ν + 1, −x⁴/64)` for `x > 0`. -/
private theorem two_cpow_mul_sqrt_mul_besselJ (s ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (2 : ℂ) ^ s * √(π * x) * besselJ ν ((x : ℂ) ^ 2 / 4) =
      √π * 2 ^ (s - 3 * ν) * (x : ℂ) ^ (1 / 2 + 2 * ν) *
        regularizedHGFun 0 {ν + 1} (-(x : ℂ) ^ 4 / 64) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  -- `(x²/8)^ν = 2^{−3ν} x^{2ν}`, with positive bases
  have hν : ((x : ℂ) ^ 2 / 4 / 2) ^ ν = 2 ^ (-(3 * ν)) * (x : ℂ) ^ (2 * ν) := by
    have h8 : (x : ℂ) ^ 2 = ((8 : ℝ) : ℂ) * ((x : ℂ) ^ 2 / 4 / 2) := by
      push_cast
      ring
    have h2 : (2 : ℂ) ^ (3 * ν) = ((8 : ℝ) : ℂ) ^ ν := by
      have h := natCast_cpow_natCast_mul 2 3 ν
      norm_num at h ⊢
      exact h
    have hx2 : (x : ℂ) ^ (2 * ν) = ((x : ℂ) ^ 2) ^ ν :=
      cpow_ofNat_mul' (by simp [arg_ofReal_of_nonneg hx.le, pi_pos])
        (by simp [arg_ofReal_of_nonneg hx.le, pi_pos.le]) ν
    rw [hx2, h8, ofReal_mul_cpow (by norm_num), ← h2, cpow_neg, ← h8,
      inv_mul_cancel_left₀ (cpow_ne_zero_iff.2 (Or.inl two_ne_zero))]
  have hs : ((√(π * x) : ℝ) : ℂ) = √π * (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_mul pi_pos.le, ofReal_mul, Real.sqrt_eq_rpow x, ofReal_cpow hx.le]
    norm_num
  rw [besselJ_def]
  dsimp only
  rw [hν, hs, show -((x : ℂ) ^ 2 / 4 / 2) ^ 2 = -(x : ℂ) ^ 4 / 64 by ring, sub_eq_add_neg,
    cpow_add _ _ two_ne_zero, cpow_add _ _ hx0]
  ring

/-- `√π 2^{−1/2} = √(π/2)`. -/
private theorem sqrt_pi_mul_two_cpow : (√π : ℂ) * 2 ^ (-(1 / 2) : ℂ) = √(π / 2) := by
  rw [Real.sqrt_div pi_pos.le, Real.sqrt_eq_rpow 2, ofReal_div, ofReal_cpow zero_le_two, cpow_neg]
  norm_num [div_eq_mul_inv]

/-- **`W(0, ±x)` through Bessel functions** (DLMF 12.14.13): for `x > 0`,
`W(0, ±x) = 2^{−5/4} √(πx) (J_{−1/4}(x²/4) ∓ J_{1/4}(x²/4))`. The sign is `ε = ±1`. -/
theorem parabolicCylinderW_zero_left {x : ℝ} (hx : 0 < x) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (parabolicCylinderW 0 (ε * x) : ℂ) = (2 : ℂ) ^ (-(5 / 4 : ℂ)) * √(π * x) *
      (besselJ (-1 / 4) ((x : ℂ) ^ 2 / 4) - ε * besselJ (1 / 4) ((x : ℂ) ^ 2 / 4)) := by
  have hm := two_cpow_mul_sqrt_mul_besselJ (-(5 / 4)) (-1 / 4) hx
  have hp := two_cpow_mul_sqrt_mul_besselJ (-(5 / 4)) (1 / 4) hx
  rw [show (-(5 / 4) - 3 * (-1 / 4) : ℂ) = -(1 / 2) by norm_num,
    show (1 / 2 + 2 * (-1 / 4) : ℂ) = 0 by norm_num, show (-1 / 4 + 1 : ℂ) = 3 / 4 by norm_num,
    sqrt_pi_mul_two_cpow, cpow_zero, mul_one] at hm
  rw [show (-(5 / 4) - 3 * (1 / 4) : ℂ) = -(2 : ℕ) by norm_num,
    show (1 / 2 + 2 * (1 / 4) : ℂ) = 1 by norm_num, show (1 / 4 + 1 : ℂ) = 5 / 4 by norm_num,
    cpow_neg _ ((2 : ℕ) : ℂ), cpow_natCast, cpow_one] at hp
  have h4 : ((ε * x : ℝ) : ℂ) ^ 4 = (x : ℂ) ^ 4 := by
    rcases hε with rfl | rfl <;> push_cast <;> ring
  rw [ofReal_parabolicCylinderW_zero_left, h4, ofReal_mul]
  linear_combination ε * hp - hm

/-- **The derivatives of `x ↦ W(0, ±x)` through Bessel functions** (DLMF 12.14.14): for `x > 0`,
`(d/dx) W(0, ±x) = −2^{−9/4} x √(πx) (J_{3/4}(x²/4) ± J_{−3/4}(x²/4))`. The sign is `ε = ±1`. -/
theorem deriv_parabolicCylinderW_zero_left {x : ℝ} (hx : 0 < x) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) :
    ((deriv (fun t => parabolicCylinderW 0 (ε * t)) x : ℝ) : ℂ) =
      -((2 : ℂ) ^ (-(9 / 4 : ℂ))) * x * √(π * x) *
        (besselJ (3 / 4) ((x : ℂ) ^ 2 / 4) + ε * besselJ (-3 / 4) ((x : ℂ) ^ 2 / 4)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hm := two_cpow_mul_sqrt_mul_besselJ (-(9 / 4)) (-3 / 4) hx
  have hp := two_cpow_mul_sqrt_mul_besselJ (-(9 / 4)) (3 / 4) hx
  rw [show (-(9 / 4) - 3 * (-3 / 4) : ℂ) = 0 by norm_num,
    show (1 / 2 + 2 * (-3 / 4) : ℂ) = -1 by norm_num, show (-3 / 4 + 1 : ℂ) = 1 / 4 by norm_num,
    cpow_zero, mul_one, cpow_neg_one] at hm
  rw [show (-(9 / 4) - 3 * (3 / 4) : ℂ) = -(1 / 2) + -(4 : ℕ) by norm_num,
    show (1 / 2 + 2 * (3 / 4) : ℂ) = (2 : ℕ) by norm_num,
    show (3 / 4 + 1 : ℂ) = 7 / 4 by norm_num, cpow_add _ _ two_ne_zero, ← mul_assoc,
    sqrt_pi_mul_two_cpow, cpow_neg _ ((4 : ℕ) : ℂ), cpow_natCast, cpow_natCast] at hp
  have h4 : ((ε * x : ℝ) : ℂ) ^ 4 = (x : ℂ) ^ 4 := by
    rcases hε with rfl | rfl <;> push_cast <;> ring
  have h4' : (ε : ℂ) * ((ε * x : ℝ) : ℂ) ^ 3 = (x : ℂ) ^ 3 := by
    rcases hε with rfl | rfl <;> push_cast <;> ring
  rw [deriv_comp_mul_left, smul_eq_mul, ofReal_mul, ofReal_deriv_parabolicCylinderW_zero_left, h4]
  generalize regularizedHGFun 0 {7 / 4} (-(x : ℂ) ^ 4 / 64) = F at hp ⊢
  generalize regularizedHGFun 0 {1 / 4} (-(x : ℂ) ^ 4 / 64) = G at hm ⊢
  have hm' : (x : ℂ) * (√π * (x : ℂ)⁻¹ * G) = √π * G := by field_simp
  linear_combination (-(√(π / 2) : ℂ) / 16 * F) * h4' + x * hp + x * ε * hm + ε * hm'

end Real
