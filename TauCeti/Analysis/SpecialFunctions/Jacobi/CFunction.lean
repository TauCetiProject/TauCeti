/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The Harish-Chandra `c`-function of the Jacobi analysis

For complex parameters `α`, `β` put `ρ = α + β + 1`. Koornwinder's `c`-function of the Jacobi
functions `φ_λ^{(α,β)}` is

`c(λ) = 2^{ρ - iλ} Γ(α + 1) Γ(iλ) / (Γ((iλ + ρ)/2) Γ((iλ + α - β + 1)/2))`,

the reciprocal of the Gamma factor of DLMF 15.9.13 at `iλ`. It is the coefficient of the
connection formula `φ_λ = c(λ) Φ_λ + c(-λ) Φ_{-λ}` between the Jacobi function and the
Harish-Chandra series `Φ_{±λ}`, it gives the leading behaviour `φ_λ(t) ~ c(λ) e^{(iλ - ρ) t}` as
`t → ∞` for `Im λ < 0`, and `(2π)⁻¹ |c(λ)|⁻²` is the density of the Plancherel measure of the
Jacobi transform. With this normalization `c(-iρ) = 1`.

Mathlib's `Γ` is `0` at its poles. So `c(λ)` is `0` where a factor of the denominator has a pole,
which is the true value of the quotient there; where `iλ` or `α + 1` lies in `{0, -1, -2, …}`, a
pole of a numerator factor, the value `0` is junk. `TauCeti.cFunction_eq_zero_iff` records exactly
where Lean's `c` is `0`.

This file proves the elementary properties of `c` that need only the Gamma function, and the
polynomial growth of the Plancherel density, which is Stirling's formula on vertical lines for the
two Gamma factors of the denominator combined with `|Γ(iλ)|² = π / (λ sinh πλ)`. Near `λ = 0` a
pole of one denominator factor is cancelled by the zero of `1 / Γ(iλ)`; both factors have a pole
at `λ = 0` only when `α + 1 ∈ {0, -1, -2, …}`, where `Γ(α + 1)` has a pole and Lean's `c` is `0`
only by Mathlib's convention.

## Main definitions

* `TauCeti.cFunction α β λ`: Koornwinder's `c`-function `c(λ)`.

## Main results

* `TauCeti.cFunction_eq_zero_iff`: `c(λ) = 0` exactly when one of `α + 1`, `iλ`, `(iλ + ρ)/2`,
  `(iλ + α - β + 1)/2` is a pole of `Γ`; in particular `c(λ) ≠ 0` for real `α`, `β` with
  `α + 1 ∉ {0, -1, …}` and real `λ ≠ 0` (`TauCeti.cFunction_ofReal_ne_zero`), and for
  `Re α > -1` and `Im λ < -|Re ρ|` (`TauCeti.cFunction_ne_zero_of_im_lt`).
* `TauCeti.conj_cFunction`, `TauCeti.cFunction_neg_ofReal`: `conj c(λ)` is the `c`-function of the
  conjugate parameters at `-conj λ`; for real `α`, `β`, `λ`, `c(-λ) = conj c(λ)`.
* `TauCeti.cFunction_neg_I_mul_rho`: the normalization `c(-iρ) = 1`.
* `TauCeti.cFunction_neg_one_div_two`: for `β = -1/2`, the case of the real hyperbolic spaces,
  the duplication formula gives `c(λ) = 2^{2α} Γ(α + 1) Γ(iλ) / (√π Γ(iλ + α + 1/2))`; as special
  cases `c ≡ 1/2` for `(α, β) = (-1/2, -1/2)`, `c(λ) = 1/(iλ)` for `(1/2, -1/2)`, and
  `|c(λ)|⁻² = πλ tanh πλ` for `(0, -1/2)`.
* `TauCeti.norm_cFunction_ofReal_inv_sq`: for real `α`, `β`, `λ`,
  `|c(λ)|⁻² = |Γ((iλ + ρ)/2)|² |Γ((iλ + α - β + 1)/2)|² λ sinh πλ / (π 4^ρ Γ(α + 1)²)`.
* `TauCeti.exists_norm_cFunction_inv_sq_le`: for real `α`, `β`,
  `|c(λ)|⁻² ≤ C (1 + |λ|)^{2α + 1}` for all real `λ`.

## References

* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.
* NIST Digital Library of Mathematical Functions, 15.9.13 (the Gamma factor of the connection
  formula), 5.4.3–5.4.4 (`|Γ|` on the lines `Re z = 0` and `Re z = 1/2`), 5.5.5 (duplication)
  and 5.11.9 (Stirling's formula on vertical lines).
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia Math. Sci. 59,
  Springer, 1995, Part II, Ch. 5, §2.4.
-/

public section

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace TauCeti

/-- **Koornwinder's `c`-function** of the Jacobi functions with parameters `α`, `β`:
`c(λ) = 2^{ρ - iλ} Γ(α + 1) Γ(iλ) / (Γ((iλ + ρ)/2) Γ((iλ + α - β + 1)/2))` with `ρ = α + β + 1`,
the reciprocal of the Gamma factor of DLMF 15.9.13 at `iλ`. Mathlib's `Γ` is `0` at its poles,
so the value `0` is junk where `iλ ∈ {0, -1, -2, …}` or `α + 1 ∈ {0, -1, -2, …}`, the poles of the
numerator factors. -/
def cFunction (α β lam : ℂ) : ℂ :=
  (2 : ℂ) ^ (α + β + 1 - I * lam) * Gamma (α + 1) * Gamma (I * lam) /
    (Gamma ((I * lam + (α + β + 1)) / 2) * Gamma ((I * lam + α - β + 1) / 2))

/-- The defining formula of `TauCeti.cFunction`. -/
theorem cFunction_def (α β lam : ℂ) :
    cFunction α β lam = (2 : ℂ) ^ (α + β + 1 - I * lam) * Gamma (α + 1) * Gamma (I * lam) /
      (Gamma ((I * lam + (α + β + 1)) / 2) * Gamma ((I * lam + α - β + 1) / 2)) :=
  (rfl)

/-- `c(λ) = 0` exactly when one of `α + 1`, `iλ`, `(iλ + ρ)/2` and `(iλ + α - β + 1)/2` is a
pole of `Γ`. -/
theorem cFunction_eq_zero_iff (α β lam : ℂ) :
    cFunction α β lam = 0 ↔ (∃ m : ℕ, α + 1 = -m) ∨ (∃ m : ℕ, I * lam = -m) ∨
      (∃ m : ℕ, (I * lam + (α + β + 1)) / 2 = -m) ∨
        (∃ m : ℕ, (I * lam + α - β + 1) / 2 = -m) := by
  simp only [cFunction, div_eq_zero_iff, mul_eq_zero, Gamma_eq_zero_iff,
    cpow_eq_zero_iff, two_ne_zero, false_and, false_or]
  tauto

/-- For real `α`, `β` with `α + 1 ∉ {0, -1, -2, …}`, the `c`-function has no zeros on the real
line except the junk value at `λ = 0`. -/
theorem cFunction_ofReal_ne_zero {α : ℝ} (β : ℝ) (hα : ∀ m : ℕ, α + 1 ≠ -m) {lam : ℝ}
    (hlam : lam ≠ 0) : cFunction α β lam ≠ 0 := by
  rw [Ne, cFunction_eq_zero_iff]
  rintro (⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩)
  · exact hα m (by exact_mod_cast hm)
  all_goals exact hlam (by simpa using congrArg Complex.im hm)

/-- For `Re α > -1` and `Im λ < -|Re ρ|`, with `ρ = α + β + 1`, the `c`-function does not vanish:
the four Gamma arguments `α + 1`, `iλ`, `(iλ + ρ)/2` and `(iλ + α - β + 1)/2` have positive real
part. -/
theorem cFunction_ne_zero_of_im_lt {α β lam : ℂ} (hα : -1 < α.re)
    (hlam : lam.im < -|(α + β + 1).re|) : cFunction α β lam ≠ 0 := by
  have hρ := neg_abs_le (α + β + 1).re
  have hρ' := le_abs_self (α + β + 1).re
  simp only [add_re, one_re] at hρ hρ' hlam
  rw [Ne, cFunction_eq_zero_iff]
  rintro (⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩) <;>
  · have h := congrArg re hm
    simp only [add_re, sub_re, one_re, I_mul_re, neg_re, natCast_re, div_ofNat_re] at h
    linarith [m.cast_nonneg (α := ℝ)]

/-- Conjugating the `c`-function conjugates the parameters and replaces `λ` by `-conj λ`. -/
theorem conj_cFunction (α β lam : ℂ) :
    conj (cFunction α β lam) = cFunction (conj α) (conj β) (-conj lam) := by
  have h2 : (2 : ℂ).arg ≠ π := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg zero_le_two]
    exact Real.pi_pos.ne
  have hpow (z : ℂ) : conj ((2 : ℂ) ^ z) = 2 ^ conj z := by
    rw [cpow_conj _ _ h2, map_ofNat]
  have hI : I * -conj lam = conj (I * lam) := by simp
  simp only [cFunction, map_div₀, map_mul, ← Gamma_conj, hpow, hI]
  congr 3 <;> simp [map_ofNat]

/-- For real `α`, `β`, `λ`, `c(-λ) = conj c(λ)`. -/
theorem cFunction_neg_ofReal (α β lam : ℝ) :
    cFunction α β (-(lam : ℂ)) = conj (cFunction α β lam) := by
  rw [conj_cFunction]
  simp

/-- **Normalization of the `c`-function**: `c(-iρ) = 1` for `α + 1, ρ ∉ {0, -1, -2, …}`. -/
theorem cFunction_neg_I_mul_rho (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k)
    (hρ : ∀ k : ℕ, α + β + 1 ≠ -k) :
    cFunction α β (-(I * (α + β + 1))) = 1 := by
  have hI : I * -(I * (α + β + 1)) = α + β + 1 := by
    rw [mul_neg, ← mul_assoc, I_mul_I]; ring
  rw [cFunction, hI, sub_self, cpow_zero, one_mul,
    show (α + β + 1 + (α + β + 1)) / 2 = α + β + 1 by ring,
    show (α + β + 1 + α - β + 1) / 2 = α + 1 by ring]
  rw [mul_comm (Gamma (α + 1))]
  exact div_self (mul_ne_zero (Gamma_ne_zero hρ) (Gamma_ne_zero hα))

/-! ### The case `β = -1/2` -/

/-- For `β = -1/2`, the case of the real hyperbolic spaces, the duplication formula of `Γ`
collapses the denominator: `c(λ) = 2^{2α} Γ(α + 1) Γ(iλ) / (√π Γ(iλ + α + 1/2))`. -/
theorem cFunction_neg_one_div_two (α lam : ℂ) :
    cFunction α (-1 / 2) lam =
      2 ^ (2 * α) * Gamma (α + 1) * Gamma (I * lam) / (√π * Gamma (I * lam + α + 1 / 2)) := by
  set P : ℂ := (2 : ℂ) ^ (1 - (I * lam + α + 1 / 2))
  have hP : P ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hexp : (2 : ℂ) ^ (α + -1 / 2 + 1 - I * lam) = 2 ^ (2 * α) * P := by
    rw [← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  have hdup := Gamma_mul_Gamma_add_half ((I * lam + α + 1 / 2) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hdup
  rw [cFunction, show (I * lam + (α + -1 / 2 + 1)) / 2 = (I * lam + α + 1 / 2) / 2 by ring,
    show (I * lam + α - -1 / 2 + 1) / 2 = (I * lam + α + 1 / 2) / 2 + 1 / 2 by ring, hdup, hexp]
  linear_combination
    (2 ^ (2 * α) * Gamma (α + 1) * Gamma (I * lam) / (√π * Gamma (I * lam + α + 1 / 2))) *
      mul_inv_cancel₀ hP

/-- The `c`-function of the Fourier cosine transform: `c^{(-1/2, -1/2)} ≡ 1/2` away from the junk
values `iλ ∈ {0, -1, -2, …}`. -/
theorem cFunction_neg_one_div_two_neg_one_div_two {lam : ℂ} (hlam : ∀ m : ℕ, I * lam ≠ -m) :
    cFunction (-1 / 2) (-1 / 2) lam = 1 / 2 := by
  have hπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hhalf : Gamma (-1 / 2 + 1) = √π := by
    rw [show (-1 / 2 + 1 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      Real.Gamma_one_half_eq]
  rw [cFunction_neg_one_div_two, hhalf, show I * lam + -1 / 2 + 1 / 2 = I * lam by ring,
    show 2 * (-1 / 2 : ℂ) = -1 by ring, cpow_neg_one]
  field_simp [Gamma_ne_zero hlam]

/-- The `c`-function of the three-dimensional real hyperbolic space:
`c^{(1/2, -1/2)}(λ) = 1/(iλ)` for `iλ ∉ {-1, -2, …}`. -/
theorem cFunction_one_div_two_neg_one_div_two {lam : ℂ}
    (hlam : ∀ m : ℕ, I * lam ≠ -(m + 1)) :
    cFunction (1 / 2) (-1 / 2) lam = (I * lam)⁻¹ := by
  rcases eq_or_ne (I * lam) 0 with h0 | h0
  · simp [cFunction_neg_one_div_two, h0]
  have hΓ : Gamma (I * lam) ≠ 0 := Gamma_ne_zero fun m ↦ by
    rcases m with _ | m
    · simpa using h0
    · simpa using hlam m
  have hπ : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hthree : Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Gamma_add_one _ (by norm_num), show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Gamma_ofReal, Real.Gamma_one_half_eq]
    push_cast
    ring
  rw [cFunction_neg_one_div_two, hthree, show I * lam + 1 / 2 + 1 / 2 = I * lam + 1 by ring,
    Gamma_add_one _ h0, show 2 * (1 / 2 : ℂ) = 1 by ring, cpow_one]
  field_simp

/-- The Plancherel density of the real hyperbolic plane: `|c^{(0, -1/2)}(λ)|⁻² = πλ tanh πλ` for
real `λ`. -/
theorem norm_cFunction_zero_neg_one_div_two_inv_sq (lam : ℝ) :
    ‖cFunction 0 (-1 / 2) lam‖⁻¹ ^ 2 = π * lam * Real.tanh (π * lam) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [cFunction_neg_one_div_two]
  have hhalf : ‖Gamma (I * lam + 1 / 2)‖ ^ 2 = π / Real.cosh (π * lam) := by
    rw [norm_Gamma_sq_of_re_eq_one_half (by simp)]
    simp
  have hI : ‖Gamma (I * lam)‖ ^ 2 = π / (lam * Real.sinh (π * lam)) := by
    rw [mul_comm, Real.norm_Gamma_mul_I_sq]
  have hπ : ‖(√π : ℂ)‖ ^ 2 = π := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_pos.le]
  have hsinh : Real.sinh (π * lam) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hlam)
  simp only [cFunction_neg_one_div_two, mul_zero, cpow_zero, add_zero, zero_add, Gamma_one, one_mul,
    norm_div, norm_mul, inv_div, div_pow, mul_pow, hhalf, hI, hπ, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (π * lam)).ne', Real.pi_ne_zero]

/-! ### The Plancherel density -/

/-- For real `α`, `β`, `λ`, the Plancherel density of the Jacobi transform in terms of the Gamma
factors of the denominator of `c`:
`|c(λ)|⁻² = |Γ((iλ + ρ)/2)|² |Γ((iλ + α - β + 1)/2)|² λ sinh πλ / (π 4^ρ Γ(α + 1)²)`. -/
theorem norm_cFunction_ofReal_inv_sq (α β lam : ℝ) :
    ‖cFunction α β lam‖⁻¹ ^ 2 =
      ‖Gamma ((I * lam + (α + β + 1)) / 2)‖ ^ 2 * ‖Gamma ((I * lam + α - β + 1) / 2)‖ ^ 2 *
        (lam * Real.sinh (π * lam)) / (π * 4 ^ (α + β + 1) * Real.Gamma (α + 1) ^ 2) := by
  have hpow : ‖(2 : ℂ) ^ ((α : ℂ) + β + 1 - I * lam)‖ = 2 ^ (α + β + 1) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos]
    simp
  have hfour : (4 : ℝ) ^ (α + β + 1) = (2 ^ (α + β + 1)) ^ 2 := by
    rw [sq, ← Real.mul_rpow zero_le_two zero_le_two]
    norm_num
  have hΓ : ‖Gamma ((α : ℂ) + 1)‖ = |Real.Gamma (α + 1)| := by
    rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal, norm_real,
      Real.norm_eq_abs]
  have hI : ‖Gamma (I * lam)‖ ^ 2 = π / (lam * Real.sinh (π * lam)) := by
    rw [mul_comm, Real.norm_Gamma_mul_I_sq]
  simp only [cFunction, norm_div, inv_div, norm_mul, div_pow, mul_pow, hpow, hΓ, sq_abs, hI, hfour]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Near the real axis, the Gamma factors of `|c(λ)|⁻²` are bounded once the zero of `1 / Γ(iλ)`
is taken into account: if `a + b ∉ {0, -1, -2, …}`, at most one of `a`, `b` is a pole of `Γ`,
and its pole is cancelled by the factor `y sinh 2πy`, which vanishes to second order at `0`. -/
private theorem exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le_of_abs_le_one {a b : ℝ}
    (hab : ∀ m : ℕ, a + b ≠ -m) :
    ∃ M, ∀ y : ℝ, |y| ≤ 1 →
      ‖Gamma (a + y * I)‖ ^ 2 * ‖Gamma (b + y * I)‖ ^ 2 * (y * Real.sinh (2 * π * y)) ≤ M := by
  set K : ℝ := 2 * π * Real.exp ((2 * π) ^ 2 / 6)
  -- `y sinh 2πy ≤ K y²` on `[-1, 1]`
  have hsinh (y : ℝ) (hy : |y| ≤ 1) : y * Real.sinh (2 * π * y) ≤ K * |y| ^ 2 := by
    have hx : 0 ≤ 2 * π * |y| := by positivity
    have hexp : Real.exp ((2 * π * |y|) ^ 2 / 6) ≤ Real.exp ((2 * π) ^ 2 / 6) :=
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hx (mul_le_of_le_one_right (by positivity) hy) 2) (by norm_num)
    calc y * Real.sinh (2 * π * y) ≤ |y| * Real.sinh (2 * π * |y|) := by
          refine (le_abs_self _).trans_eq ?_
          rw [abs_mul, Real.abs_sinh, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ |y| * (2 * π * |y| * Real.exp ((2 * π * |y|) ^ 2 / 6)) :=
          mul_le_mul_of_nonneg_left (Real.sinh_le_mul_exp_sq_div_six hx) (abs_nonneg y)
      _ ≤ |y| * (2 * π * |y| * Real.exp ((2 * π) ^ 2 / 6)) := by gcongr
      _ = K * |y| ^ 2 := by ring
  -- off the poles, `Γ` is bounded on the segment
  have hbdd (c : ℝ) (hc : ∀ m : ℕ, c ≠ -m) :
      ∃ M, ∀ y : ℝ, |y| ≤ 1 → ‖Gamma (c + y * I)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_Gamma_add_mul_I (w := c) (by simpa using hc)).continuousOn
    exact ⟨M, fun y hy ↦ hM y (abs_le.mp hy)⟩
  -- at a pole, `‖Γ(c + iy)‖ |y| ≤ 1`
  have hmul (c : ℝ) : ∃ M, ∀ y : ℝ, |y| ≤ 1 → ‖Gamma (c + y * I)‖ * |y| ≤ M := by
    by_cases hc : ∃ k : ℕ, c = -k
    · obtain ⟨k, rfl⟩ := hc
      refine ⟨1, fun y _ ↦ ?_⟩
      simpa using norm_Gamma_mul_abs_im_le_one (s := ((-k : ℝ) : ℂ) + y * I) (k := k) (by simp)
    · obtain ⟨M, hM⟩ := hbdd c (by simpa using hc)
      exact ⟨M, fun y hy ↦ (mul_le_of_le_one_right (norm_nonneg _) hy).trans (hM y hy)⟩
  -- one factor bounded, the other with its pole cancelled
  have key (c d : ℝ) (hc : ∀ m : ℕ, c ≠ -m) :
      ∃ M, ∀ y : ℝ, |y| ≤ 1 →
        ‖Gamma (c + y * I)‖ ^ 2 * ‖Gamma (d + y * I)‖ ^ 2 * (y * Real.sinh (2 * π * y)) ≤ M := by
    obtain ⟨Mc, hMc⟩ := hbdd c hc
    obtain ⟨Md, hMd⟩ := hmul d
    refine ⟨K * Mc ^ 2 * Md ^ 2, fun y hy ↦ ?_⟩
    calc _ ≤ ‖Gamma (c + y * I)‖ ^ 2 * ‖Gamma (d + y * I)‖ ^ 2 * (K * |y| ^ 2) :=
          mul_le_mul_of_nonneg_left (hsinh y hy) (by positivity)
      _ = K * ‖Gamma (c + y * I)‖ ^ 2 * (‖Gamma (d + y * I)‖ * |y|) ^ 2 := by ring
      _ ≤ K * Mc ^ 2 * Md ^ 2 := by
          gcongr
          · exact hMc y hy
          · exact hMd y hy
  by_cases ha : ∃ k : ℕ, a = -k
  · obtain ⟨k, rfl⟩ := ha
    have hb : ∀ m : ℕ, b ≠ -m := fun m hm ↦ hab (k + m) (by rw [hm]; push_cast; ring)
    obtain ⟨M, hM⟩ := key b (-k) hb
    exact ⟨M, fun y hy ↦ (le_of_eq (by ring)).trans (hM y hy)⟩
  · exact key a b (by simpa using ha)

/-- Away from the real axis, Stirling's formula on vertical lines bounds the Gamma factors of
`|c(λ)|⁻²`: their exponential decay cancels the growth of `y sinh 2πy`, leaving the power
`(1 + |y|)^{2(a + b) - 1}`. -/
private theorem exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le_of_one_le_abs (a b : ℝ) :
    ∃ C, ∀ y : ℝ, 1 ≤ |y| →
      ‖Gamma (a + y * I)‖ ^ 2 * ‖Gamma (b + y * I)‖ ^ 2 * (y * Real.sinh (2 * π * y)) ≤
        C * (1 + |y|) ^ (2 * (a + b) - 1) := by
  -- Stirling's bound on the line `Re s = c`
  have hline (c : ℝ) : ∃ C, ∀ y : ℝ, 1 ≤ |y| →
      ‖Gamma (c + y * I)‖ ≤ C * (1 + |y|) ^ (c - 1 / 2) * Real.exp (-(π / 2) * |y|) := by
    obtain ⟨C, -, h⟩ := exists_norm_Gamma_vertical_strip_le c c one_pos
    exact ⟨C, fun y hy ↦ by simpa using h (c + y * I) (by simp) (by simpa using hy)⟩
  obtain ⟨Ca, ha⟩ := hline a
  obtain ⟨Cb, hb⟩ := hline b
  refine ⟨Ca ^ 2 * Cb ^ 2, fun y hy ↦ ?_⟩
  set w : ℝ := 1 + |y|
  set E : ℝ := Real.exp (-(π / 2) * |y|)
  have hw : 0 < w := by positivity
  have hsym : y * Real.sinh (2 * π * y) = |y| * Real.sinh (2 * π * |y|) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, neg_mul_neg]
  have hsinh : |y| * Real.sinh (2 * π * |y|) ≤ w * Real.exp (2 * π * |y|) := by
    gcongr
    · linarith
    · rw [Real.sinh_eq]
      linarith [Real.exp_pos (-(2 * π * |y|)), Real.exp_pos (2 * π * |y|)]
  -- the exponentials cancel, and the powers of `w` add up
  have hE : E ^ 4 * Real.exp (2 * π * |y|) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have hW : w ^ (2 * (a + b) - 1) = (w ^ (a - 1 / 2)) ^ 2 * (w ^ (b - 1 / 2)) ^ 2 * w := by
    rw [show 2 * (a + b) - 1 = (a - 1 / 2) + (a - 1 / 2) + (b - 1 / 2) + (b - 1 / 2) + 1 by ring,
      Real.rpow_add hw, Real.rpow_add hw, Real.rpow_add hw, Real.rpow_add hw, Real.rpow_one]
    ring
  rw [hsym, hW]
  calc _ ≤ (Ca * w ^ (a - 1 / 2) * E) ^ 2 * (Cb * w ^ (b - 1 / 2) * E) ^ 2 *
        (w * Real.exp (2 * π * |y|)) := by
        gcongr ?_ ^ 2 * ?_ ^ 2 * ?_
        · exact ha y hy
        · exact hb y hy
    _ = _ := by
        linear_combination
          (Ca ^ 2 * Cb ^ 2 * (w ^ (a - 1 / 2)) ^ 2 * (w ^ (b - 1 / 2)) ^ 2 * w) * hE

/-- The Gamma factors of `|c(λ)|⁻²` at `λ = 2y`, bounded on the whole line by
`C (1 + |y|)^{2(a + b) - 1}` when `a + b ∉ {0, -1, -2, …}`. -/
private theorem exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le {a b : ℝ} (hab : ∀ m : ℕ, a + b ≠ -m) :
    ∃ C, 0 ≤ C ∧ ∀ y : ℝ,
      ‖Gamma (a + y * I)‖ ^ 2 * ‖Gamma (b + y * I)‖ ^ 2 * (y * Real.sinh (2 * π * y)) ≤
        C * (1 + |y|) ^ (2 * (a + b) - 1) := by
  obtain ⟨M, hM⟩ := exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le_of_abs_le_one hab
  obtain ⟨C, hC⟩ := exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le_of_one_le_abs a b
  set e : ℝ := 2 * (a + b) - 1
  refine ⟨max M 0 * 2 ^ |e| + max C 0, by positivity, fun y ↦ ?_⟩
  have hw : 0 < 1 + |y| := by positivity
  rcases le_total |y| 1 with hy | hy
  · -- near the real axis the bound is a constant, and `1 ≤ 2^{|e|} (1 + |y|)^e` there
    have hone : 1 ≤ 2 ^ |e| * (1 + |y|) ^ e := by
      calc (1 : ℝ) = (1 + |y|) ^ (-e) * (1 + |y|) ^ e := by
            rw [← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero]
        _ ≤ 2 ^ |e| * (1 + |y|) ^ e := by
            gcongr
            calc (1 + |y|) ^ (-e) ≤ (1 + |y|) ^ |e| :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (neg_le_abs e)
              _ ≤ 2 ^ |e| := by gcongr; linarith
    calc _ ≤ max M 0 := (hM y hy).trans (le_max_left _ _)
      _ ≤ max M 0 * (2 ^ |e| * (1 + |y|) ^ e) := le_mul_of_one_le_right (le_max_right _ _) hone
      _ ≤ (max M 0 * 2 ^ |e| + max C 0) * (1 + |y|) ^ e := by
          rw [add_mul, mul_assoc]
          exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ max C 0 * (1 + |y|) ^ e := (hC y hy).trans (by gcongr; exact le_max_left _ _)
      _ ≤ (max M 0 * 2 ^ |e| + max C 0) * (1 + |y|) ^ e := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- **Polynomial growth of the Plancherel density**: for real `α` and `β`,
`|c(λ)|⁻² ≤ C (1 + |λ|)^{2α + 1}` on the real line. The statement is meaningful for
`α + 1 ∉ {0, -1, -2, …}`; when `α + 1 ∈ {0, -1, -2, …}` it holds with `C = 0` only because of
Mathlib's convention that `Γ` is `0` at its poles: then `1 / Γ(α + 1) = 0`, so Lean's density
`|c(λ)|⁻²` is `0`. -/
theorem exists_norm_cFunction_inv_sq_le (α β : ℝ) :
    ∃ C, ∀ lam : ℝ, ‖cFunction α β lam‖⁻¹ ^ 2 ≤ C * (1 + |lam|) ^ (2 * α + 1) := by
  by_cases hα : ∃ m : ℕ, α + 1 = -m
  · -- Mathlib's `Γ(α + 1)` is `0` at the pole, so Lean's density `|c(λ)|⁻²` is `0`
    have hΓ : Real.Gamma (α + 1) = 0 := (Real.Gamma_eq_zero_iff _).mpr hα
    refine ⟨0, fun lam ↦ ?_⟩
    rw [norm_cFunction_ofReal_inv_sq, hΓ]
    simp
  set a : ℝ := (α + β + 1) / 2
  set b : ℝ := (α - β + 1) / 2
  set e : ℝ := 2 * α + 1
  have he : 2 * (a + b) - 1 = e := by simp only [a, b, e]; ring
  -- `|c(λ)|⁻²` is a constant `K` times the Gamma factors at `y = λ / 2`
  obtain ⟨K, hK, hform⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ lam : ℝ, ‖cFunction α β lam‖⁻¹ ^ 2 =
      K * (‖Gamma (a + (lam / 2 : ℝ) * I)‖ ^ 2 * ‖Gamma (b + (lam / 2 : ℝ) * I)‖ ^ 2 *
        ((lam / 2) * Real.sinh (2 * π * (lam / 2)))) := by
    refine ⟨2 * (π * 4 ^ (α + β + 1) * Real.Gamma (α + 1) ^ 2)⁻¹, by positivity, fun lam ↦ ?_⟩
    rw [norm_cFunction_ofReal_inv_sq,
      show (I * lam + (α + β + 1)) / 2 = (a : ℂ) + (lam / 2 : ℝ) * I by push_cast [a]; ring,
      show (I * lam + α - β + 1) / 2 = (b : ℂ) + (lam / 2 : ℝ) * I by push_cast [b]; ring]
    rw [show 2 * π * (lam / 2) = π * lam by ring]
    ring
  obtain ⟨C, hC0, hC⟩ := exists_Gamma_sq_mul_Gamma_sq_mul_sinh_le (a := a) (b := b)
    (by rw [show a + b = α + 1 by ring]; simpa using hα)
  refine ⟨K * (C * 2 ^ |e|), fun lam ↦ ?_⟩
  rw [hform, mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  -- `(1 + |λ|/2)^e ≤ 2^{|e|} (1 + |λ|)^e` for either sign of `e`
  have hw : 0 < 1 + |lam| := by positivity
  have hhalf : (1 + |lam / 2|) ^ e ≤ 2 ^ |e| * (1 + |lam|) ^ e := by
    have hy : |lam / 2| = |lam| / 2 := by rw [abs_div, abs_two]
    rcases le_total 0 e with he | he
    · calc (1 + |lam / 2|) ^ e ≤ (1 + |lam|) ^ e :=
            Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg lam]) he
        _ ≤ 2 ^ |e| * (1 + |lam|) ^ e :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two (abs_nonneg e))
    · calc (1 + |lam / 2|) ^ e ≤ ((1 + |lam|) / 2) ^ e :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg lam]) he
        _ = 2 ^ |e| * (1 + |lam|) ^ e := by
            rw [Real.div_rpow hw.le zero_le_two, abs_of_nonpos he, Real.rpow_neg zero_le_two]
            ring
  calc _ ≤ C * (1 + |lam / 2|) ^ e := he ▸ hC (lam / 2)
    _ ≤ C * (2 ^ |e| * (1 + |lam|) ^ e) := mul_le_mul_of_nonneg_left hhalf hC0
    _ = C * 2 ^ |e| * (1 + |lam|) ^ e := by ring

end TauCeti
