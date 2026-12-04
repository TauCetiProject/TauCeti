/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Constant
import TauCeti.Analysis.ODE.DiracSystem.Scattering.RealPotential.Basic

/-!
# Checks: the reflection coefficient of a constant potential on `[0, T]`

The scattering data at time `T` see the potential only on `[0, T]`, so for `q = c 1_[0, T]` they
are those of the constant potential `c`.

* **Real frequencies above `|c|`.** For real `x` with `|c| < |x|` and `κ = √(x² - |c|²)`,
  `|ρ(T, x)|² = |c|² sin²(κT) / (κ² + |c|² sin²(κT))`
  (`TauCeti.Examples.DiracConstant.norm_sq_diracScatteringRho_const`).
* **At `x = 0`.** `ρ(T, 0) = (c / |c|) tanh(|c| T)`
  (`TauCeti.Examples.DiracConstant.diracScatteringRho_const_zero`); for `q = 1_[0, 1]` this is
  `tanh 1` (`TauCeti.Examples.DiracConstant.diracScatteringRho_one_one_zero`), and it is `< 1`.
-/

public section

open Complex

namespace TauCeti.Examples.DiracConstant

/-- **Real frequencies above `|c|`.** For a constant potential `c`, real `x` with `|c| < |x|`
and `κ = √(x² - |c|²)`, `|ρ(T, x)|² = |c|² sin²(κT) / (κ² + |c|² sin²(κT))`. -/
theorem norm_sq_diracScatteringRho_const (c : ℂ) {x : ℝ} (hx : ‖c‖ < |x|) (T : ℝ) :
    ‖diracScatteringRho (fun _ ↦ c) T x‖ ^ 2 =
      ‖c‖ ^ 2 * Real.sin (√(x ^ 2 - ‖c‖ ^ 2) * T) ^ 2 /
        (√(x ^ 2 - ‖c‖ ^ 2) ^ 2 + ‖c‖ ^ 2 * Real.sin (√(x ^ 2 - ‖c‖ ^ 2) * T) ^ 2) := by
  set l := √(x ^ 2 - ‖c‖ ^ 2)
  have hpos : 0 < x ^ 2 - ‖c‖ ^ 2 := by
    nlinarith [norm_nonneg c, abs_nonneg x, sq_abs x]
  have hl0 : 0 < l := Real.sqrt_pos.2 hpos
  have hl2 : l ^ 2 = x ^ 2 - ‖c‖ ^ 2 := Real.sq_sqrt hpos.le
  have hκ : (l : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl0.ne') I_ne_zero
  have hκ2 : ((l : ℂ) * I) ^ 2 = (‖c‖ : ℂ) ^ 2 - (x : ℂ) ^ 2 := by
    rw [mul_pow, I_sq, ← ofReal_pow, hl2]
    push_cast
    ring
  rw [diracScatteringRho_const c x hκ hκ2 T]
  have hsin : sinh (T * ((l : ℂ) * I)) = Real.sin (l * T) * I := by
    rw [← mul_assoc, sinh_mul_I, mul_comm (T : ℂ), ← ofReal_mul, ← ofReal_sin]
  have hcos : cosh (T * ((l : ℂ) * I)) = Real.cos (l * T) := by
    rw [← mul_assoc, cosh_mul_I, mul_comm (T : ℂ), ← ofReal_mul, ← ofReal_cos]
  rw [hsin, hcos]
  set s := Real.sin (l * T)
  set co := Real.cos (l * T)
  -- the denominator is `i (l cos + i x sin) = x sin + i l cos` up to the sign of `I²`
  have hden : (l : ℂ) * I * co - I * x * (s * I) = (x * s : ℝ) + (l * co : ℝ) * I := by
    push_cast
    linear_combination (-(x : ℂ) * s) * I_sq
  rw [hden]
  simp only [norm_div, norm_mul, norm_I, mul_one, div_pow, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm ((x * s : ℝ) + (l * co : ℝ) * I), normSq_add_mul_I]
  congr 1
  linear_combination l ^ 2 * Real.sin_sq_add_cos_sq (l * T) - s ^ 2 * hl2

/-- **At `x = 0`.** For a constant potential `c`, `ρ(T, 0) = (c / |c|) tanh(|c| T)`. -/
theorem diracScatteringRho_const_zero (c : ℂ) (T : ℝ) :
    diracScatteringRho (fun _ ↦ c) T 0 = c / ‖c‖ * Real.tanh (T * ‖c‖) := by
  rw [diracScatteringRho_def, diracScatteringA_const_zero, diracScatteringB_const_zero,
    Real.tanh_eq_sinh_div_cosh, ofReal_div, mul_div_assoc]

/-- **`q = 1_[0, 1]` at `x = 0`**: `ρ(1, 0) = tanh 1`. -/
theorem diracScatteringRho_one_one_zero : diracScatteringRho (fun _ ↦ 1) 1 0 = Real.tanh 1 := by
  rw [diracScatteringRho_const_zero]
  simp

/-- `tanh 1 < 1`: the reflection coefficient of `1_[0, 1]` at `0` has modulus less than one. -/
theorem norm_diracScatteringRho_one_one_zero_lt_one :
    ‖diracScatteringRho (fun _ ↦ 1) 1 0‖ < 1 := by
  rw [diracScatteringRho_one_one_zero, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one 1

end TauCeti.Examples.DiracConstant
