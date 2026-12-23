/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# Maclaurin series of the solutions of the oscillatory Weber equation

For real `a`, the oscillatory Weber equation `w'' + (x²/4 − a) w = 0` (DLMF 12.2.3) has the even
and odd solutions

`w₁(a, x) = u₁(−ia, e^{iπ/4} x)`, `w₂(a, x) = e^{−iπ/4} u₂(−ia, e^{iπ/4} x)`,

with initial values `(1, 0)` and `(0, 1)`, where `u₁`, `u₂` are the even and odd solutions of
Weber's equation (`TauCeti.parabolicCylinderEven`, `TauCeti.parabolicCylinderOdd`). The real
solution is `W(a, x) = W(a, 0) w₁(a, x) + W′(a, 0) w₂(a, x)` (DLMF 12.14.8). This file proves the
Maclaurin series (DLMF 12.14.9–12.14.12)

`w₁(a, x) = ∑ αₙ(a) x^{2n} / (2n)!`, `w₂(a, x) = ∑ βₙ(a) x^{2n+1} / (2n+1)!`,

where `α₀ = β₀ = 1`, `α₁ = β₁ = a` and

`αₙ₊₂ = a αₙ₊₁ − (n + 1)(2n + 1) αₙ / 2`, `βₙ₊₂ = a βₙ₊₁ − (n + 1)(2n + 3) βₙ / 2`.

The series converge absolutely for every complex argument, and for real `x` their terms are real.
The proof is the same for every entire solution `f` of `w'' = (a − z²/4) w`: differentiating the
equation `n` times at `0` gives `f⁽ⁿ⁺²⁾(0) = a f⁽ⁿ⁾(0) − n(n − 1) f⁽ⁿ⁻²⁾(0) / 4`, so the even and
odd Taylor coefficients of `f` are `f(0) αₙ` and `f′(0) βₙ`, and an entire function is the sum of
its Taylor series.

## Main definitions

* `Real.parabolicCylinderWEvenCoeff`, `Real.parabolicCylinderWOddCoeff`: the coefficients
  `αₙ(a)` and `βₙ(a)` (DLMF 12.14.11–12.14.12).

## Main results

* `TauCeti.iteratedDeriv_add_two_zero_of_oscillatory_weber_ode`: the recurrence for the
  derivatives at `0` of an entire solution of `w'' = (a − z²/4) w`.
* `TauCeti.hasSum_of_oscillatory_weber_ode`: every entire solution `f` of `w'' = (a − z²/4) w` is
  `∑ (f(0) αₙ z^{2n} / (2n)! + f′(0) βₙ z^{2n+1} / (2n+1)!)`.
* `Real.hasSum_parabolicCylinderEven_exp_pi_mul_I_div_four_mul`,
  `Real.hasSum_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd`: the series of `w₁` and `w₂`
  at every complex argument, and
  `Real.summable_norm_parabolicCylinderWEvenCoeff_mul_pow_div_factorial`,
  `Real.summable_norm_parabolicCylinderWOddCoeff_mul_pow_div_factorial`: their absolute
  convergence.
* `Real.hasSum_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul`,
  `Real.hasSum_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd`: the real series of `w₁`
  and `w₂` on the real line (DLMF 12.14.9–12.14.10).
* `Real.hasSum_parabolicCylinderW`: the resulting series of `W(a, x)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.14(v)](https://dlmf.nist.gov/12.14.v).
-/

public section

noncomputable section

open Complex

open scoped Real Nat

namespace Real

/-- The coefficients `αₙ(a)` of the Maclaurin series `∑ αₙ(a) x^{2n} / (2n)!` of the even solution
`u₁(−ia, e^{iπ/4} x)` of the oscillatory Weber equation `w'' + (x²/4 − a) w = 0`:
`α₀ = 1`, `α₁ = a` and `αₙ₊₂ = a αₙ₊₁ − (n + 1)(2n + 1) αₙ / 2` (DLMF 12.14.9, 12.14.11). -/
def parabolicCylinderWEvenCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => a * parabolicCylinderWEvenCoeff a (n + 1) -
      (n + 1) * (2 * n + 1) / 2 * parabolicCylinderWEvenCoeff a n

/-- The coefficients `βₙ(a)` of the Maclaurin series `∑ βₙ(a) x^{2n+1} / (2n+1)!` of the odd
solution `e^{−iπ/4} u₂(−ia, e^{iπ/4} x)` of the oscillatory Weber equation
`w'' + (x²/4 − a) w = 0`: `β₀ = 1`, `β₁ = a` and `βₙ₊₂ = a βₙ₊₁ − (n + 1)(2n + 3) βₙ / 2`
(DLMF 12.14.10, 12.14.12). -/
def parabolicCylinderWOddCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => a * parabolicCylinderWOddCoeff a (n + 1) -
      (n + 1) * (2 * n + 3) / 2 * parabolicCylinderWOddCoeff a n

/-- `α₀(a) = 1`. -/
@[simp]
theorem parabolicCylinderWEvenCoeff_zero (a : ℝ) : parabolicCylinderWEvenCoeff a 0 = 1 :=
  (rfl)

/-- `α₁(a) = a`. -/
@[simp]
theorem parabolicCylinderWEvenCoeff_one (a : ℝ) : parabolicCylinderWEvenCoeff a 1 = a :=
  (rfl)

/-- The recurrence `αₙ₊₂ = a αₙ₊₁ − (n + 1)(2n + 1) αₙ / 2` (DLMF 12.14.11). -/
theorem parabolicCylinderWEvenCoeff_add_two (a : ℝ) (n : ℕ) :
    parabolicCylinderWEvenCoeff a (n + 2) = a * parabolicCylinderWEvenCoeff a (n + 1) -
      (n + 1) * (2 * n + 1) / 2 * parabolicCylinderWEvenCoeff a n :=
  (rfl)

/-- `β₀(a) = 1`. -/
@[simp]
theorem parabolicCylinderWOddCoeff_zero (a : ℝ) : parabolicCylinderWOddCoeff a 0 = 1 :=
  (rfl)

/-- `β₁(a) = a`. -/
@[simp]
theorem parabolicCylinderWOddCoeff_one (a : ℝ) : parabolicCylinderWOddCoeff a 1 = a :=
  (rfl)

/-- The recurrence `βₙ₊₂ = a βₙ₊₁ − (n + 1)(2n + 3) βₙ / 2` (DLMF 12.14.12). -/
theorem parabolicCylinderWOddCoeff_add_two (a : ℝ) (n : ℕ) :
    parabolicCylinderWOddCoeff a (n + 2) = a * parabolicCylinderWOddCoeff a (n + 1) -
      (n + 1) * (2 * n + 3) / 2 * parabolicCylinderWOddCoeff a n :=
  (rfl)

end Real

namespace TauCeti

open Real

/-- **Taylor coefficients of solutions of the oscillatory Weber equation.** If `f` is entire and
solves `w'' = (a − z²/4) w` (DLMF 12.2.3), then its derivatives at the origin satisfy
`f⁽ⁿ⁺²⁾(0) = a f⁽ⁿ⁾(0) − n (n − 1) f⁽ⁿ⁻²⁾(0) / 4`: this is the `n`-th derivative of the equation at
`0`. For `n < 2` the last term vanishes, whatever `n - 2` means in `ℕ`. -/
theorem iteratedDeriv_add_two_zero_of_oscillatory_weber_ode {a : ℂ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hode : ∀ z, deriv^[2] f z = (a - z ^ 2 / 4) * f z) (n : ℕ) :
    iteratedDeriv (n + 2) f 0 =
      a * iteratedDeriv n f 0 - (n : ℂ) * (n - 1) / 4 * iteratedDeriv (n - 2) f 0 := by
  have hcn : ContDiff ℂ n f := hf.contDiff
  -- `z ^ 2` is written as `(z - 0) ^ 2` to match `iteratedDeriv_pow_sub_smul` at the point `0`
  have hd : deriv (deriv f) = fun z => a * f z - 4⁻¹ * ((z - 0) ^ 2 • f z) := by
    funext z
    have h := hode z
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    rw [h, sub_zero, smul_eq_mul]
    ring
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hd,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow_sub_smul n 2 hcn.contDiffAt, nsmul_eq_mul]
  rcases n with _ | n
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.add_sub_cancel,
      mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- The even and odd derivatives at `0` of an entire solution `f` of `w'' = (a − z²/4) w`, for
real `a`: `f⁽²ᵐ⁾(0) = f(0) αₘ(a)` and `f⁽²ᵐ⁺¹⁾(0) = f′(0) βₘ(a)`. -/
private theorem iteratedDeriv_two_mul_zero_of_oscillatory_weber_ode {a : ℝ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hode : ∀ z, deriv^[2] f z = (a - z ^ 2 / 4) * f z) (m : ℕ) :
    iteratedDeriv (2 * m) f 0 = f 0 * parabolicCylinderWEvenCoeff a m ∧
      iteratedDeriv (2 * m + 1) f 0 = deriv f 0 * parabolicCylinderWOddCoeff a m := by
  have hrec := iteratedDeriv_add_two_zero_of_oscillatory_weber_ode hf hode
  -- two-step induction on `m`
  suffices h : ∀ m : ℕ,
      (iteratedDeriv (2 * m) f 0 = f 0 * parabolicCylinderWEvenCoeff a m ∧
        iteratedDeriv (2 * m + 1) f 0 = deriv f 0 * parabolicCylinderWOddCoeff a m) ∧
      (iteratedDeriv (2 * m + 2) f 0 = f 0 * parabolicCylinderWEvenCoeff a (m + 1) ∧
        iteratedDeriv (2 * m + 3) f 0 = deriv f 0 * parabolicCylinderWOddCoeff a (m + 1)) by
    exact (h m).1
  intro m
  induction m with
  | zero =>
    have h2 := hrec 0
    have h3 := hrec 1
    norm_num at h2 h3
    refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
    · simp [h2, mul_comm]
    · simp [h3, mul_comm]
  | succ m ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · have h := hrec (2 * m + 2)
      rw [show 2 * m + 2 + 2 = 2 * (m + 1) + 2 by ring, show 2 * m + 2 - 2 = 2 * m by omega,
        ih.1.1, ih.2.1] at h
      rw [h, show m + 1 + 1 = m + 2 by ring, parabolicCylinderWEvenCoeff_add_two]
      push_cast
      ring
    · have h := hrec (2 * m + 3)
      rw [show 2 * m + 3 + 2 = 2 * (m + 1) + 3 by ring, show 2 * m + 3 - 2 = 2 * m + 1 by omega,
        ih.1.2, ih.2.2] at h
      rw [h, show m + 1 + 1 = m + 2 by ring, parabolicCylinderWOddCoeff_add_two]
      push_cast
      ring

/-- **Maclaurin series of the solutions of the oscillatory Weber equation.** Every entire
solution `f` of `w'' = (a − z²/4) w` (DLMF 12.2.3), for real `a`, is the sum
`f(z) = ∑ (f(0) αₙ(a) z^{2n} / (2n)! + f′(0) βₙ(a) z^{2n+1} / (2n+1)!)`
for every complex `z` (DLMF 12.14.9–12.14.12). -/
theorem hasSum_of_oscillatory_weber_ode {a : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (a - z ^ 2 / 4) * f z) (z : ℂ) :
    HasSum (fun n : ℕ => f 0 * parabolicCylinderWEvenCoeff a n * z ^ (2 * n) / (2 * n)! +
      deriv f 0 * parabolicCylinderWOddCoeff a n * z ^ (2 * n + 1) / (2 * n + 1)!) (f z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hf 0 z
  have he := h.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho := h.summable.comp_injective
    ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  rw [h.unique (he.hasSum.even_add_odd ho.hasSum)]
  convert he.hasSum.add ho.hasSum using 2 with n
  have hd := iteratedDeriv_two_mul_zero_of_oscillatory_weber_ode hf hode n
  simp only [Function.comp_apply, sub_zero, smul_eq_mul, hd.1, hd.2]
  ring

end TauCeti

namespace Real

open TauCeti

/-- `x ↦ u₁(−ia, e^{iπ/4} x)` is entire and solves `w'' = (a − x²/4) w`. -/
private theorem oscillatory_weber_ode_parabolicCylinderEven (a : ℝ) :
    Differentiable ℂ (fun z => parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z)) ∧
      ∀ z, deriv^[2] (fun z => parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z)) z =
        (a - z ^ 2 / 4) *
          parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z) := by
  have h := differentiable_parabolicCylinderEven (-(I * a))
  exact ⟨by fun_prop, weber_ode_comp_exp_pi_mul_I_div_four
    (deriv_deriv_parabolicCylinderEven (-(I * a)))⟩

/-- `x ↦ e^{−iπ/4} u₂(−ia, e^{iπ/4} x)` is entire and solves `w'' = (a − x²/4) w`. -/
private theorem oscillatory_weber_ode_parabolicCylinderOdd (a : ℝ) :
    Differentiable ℂ (fun z => Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z)) ∧
      ∀ z, deriv^[2] (fun z => Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z)) z =
        (a - z ^ 2 / 4) * (Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z)) := by
  have h := differentiable_parabolicCylinderOdd (-(I * a))
  exact ⟨by fun_prop, weber_ode_comp_exp_pi_mul_I_div_four
    (f := fun w => Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) w)
    (weber_ode_const_mul (deriv_deriv_parabolicCylinderOdd (-(I * a))) _)⟩

/-- **The Maclaurin series of the even solution** `w₁(a, z) = u₁(−ia, e^{iπ/4} z)` of the
oscillatory Weber equation: `w₁(a, z) = ∑ αₙ(a) z^{2n} / (2n)!` for real `a` and every complex `z`
(DLMF 12.14.9). -/
theorem hasSum_parabolicCylinderEven_exp_pi_mul_I_div_four_mul (a : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (parabolicCylinderWEvenCoeff a n : ℂ) * z ^ (2 * n) / (2 * n)!)
      (parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z)) := by
  obtain ⟨hf, hode⟩ := oscillatory_weber_ode_parabolicCylinderEven a
  simpa [deriv_comp_mul_left] using hasSum_of_oscillatory_weber_ode hf hode z

/-- **The Maclaurin series of the odd solution** `w₂(a, z) = e^{−iπ/4} u₂(−ia, e^{iπ/4} z)` of the
oscillatory Weber equation: `w₂(a, z) = ∑ βₙ(a) z^{2n+1} / (2n+1)!` for real `a` and every
complex `z` (DLMF 12.14.10). -/
theorem hasSum_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd (a : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (parabolicCylinderWOddCoeff a n : ℂ) * z ^ (2 * n + 1) / (2 * n + 1)!)
      (Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z)) := by
  obtain ⟨hf, hode⟩ := oscillatory_weber_ode_parabolicCylinderOdd a
  -- `e^{−iπ/4} e^{iπ/4} = 1`
  have h : Complex.exp (-(π * I / 4)) * Complex.exp (π * I / 4) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hd : deriv (fun z => Complex.exp (-(π * I / 4)) *
      parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z)) 0 = 1 := by
    simp only [deriv_const_mul_field', deriv_comp_mul_left, mul_zero,
      deriv_parabolicCylinderOdd_zero_right, smul_eq_mul, mul_one, h]
  simpa [hd] using hasSum_of_oscillatory_weber_ode hf hode z

/-- The Maclaurin series of the even solution of the oscillatory Weber equation converges
absolutely at every complex argument. -/
theorem summable_norm_parabolicCylinderWEvenCoeff_mul_pow_div_factorial (a : ℝ) (z : ℂ) :
    Summable fun n : ℕ => ‖(parabolicCylinderWEvenCoeff a n : ℂ) * z ^ (2 * n) / (2 * n)!‖ :=
  summable_norm_iff.mpr (hasSum_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a z).summable

/-- The Maclaurin series of the odd solution of the oscillatory Weber equation converges
absolutely at every complex argument. -/
theorem summable_norm_parabolicCylinderWOddCoeff_mul_pow_div_factorial (a : ℝ) (z : ℂ) :
    Summable fun n : ℕ =>
      ‖(parabolicCylinderWOddCoeff a n : ℂ) * z ^ (2 * n + 1) / (2 * n + 1)!‖ :=
  summable_norm_iff.mpr (hasSum_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd a z).summable

/-- **The Maclaurin series of the even solution on the real line** (DLMF 12.14.9):
`w₁(a, x) = Re u₁(−ia, e^{iπ/4} x) = ∑ αₙ(a) x^{2n} / (2n)!` for real `a` and `x`. -/
theorem hasSum_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul (a x : ℝ) :
    HasSum (fun n : ℕ => parabolicCylinderWEvenCoeff a n * x ^ (2 * n) / (2 * n)!)
      (parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x)).re := by
  convert Complex.hasSum_re (hasSum_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a x) using 1
  funext n
  norm_cast

/-- **The Maclaurin series of the odd solution on the real line** (DLMF 12.14.10):
`w₂(a, x) = Re (e^{−iπ/4} u₂(−ia, e^{iπ/4} x)) = ∑ βₙ(a) x^{2n+1} / (2n+1)!` for real `a`
and `x`. -/
theorem hasSum_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd (a x : ℝ) :
    HasSum (fun n : ℕ => parabolicCylinderWOddCoeff a n * x ^ (2 * n + 1) / (2 * n + 1)!)
      (Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x)).re := by
  convert Complex.hasSum_re
    (hasSum_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd a x) using 1
  funext n
  norm_cast

/-- **The Maclaurin series of `W(a, x)`** (DLMF 12.14.8–12.14.10):
`W(a, x) = ∑ (W(a, 0) αₙ(a) x^{2n} / (2n)! + W′(a, 0) βₙ(a) x^{2n+1} / (2n+1)!)` for real `a`
and `x`. -/
theorem hasSum_parabolicCylinderW (a x : ℝ) :
    HasSum (fun n : ℕ =>
      parabolicCylinderWZero a * parabolicCylinderWEvenCoeff a n * x ^ (2 * n) / (2 * n)! +
        parabolicCylinderWDerivZero a * parabolicCylinderWOddCoeff a n * x ^ (2 * n + 1) /
          (2 * n + 1)!) (parabolicCylinderW a x) := by
  have h := ((hasSum_re_parabolicCylinderEven_exp_pi_mul_I_div_four_mul a x).mul_left
    (parabolicCylinderWZero a)).add
      ((hasSum_re_exp_neg_pi_mul_I_div_four_mul_parabolicCylinderOdd a x).mul_left
        (parabolicCylinderWDerivZero a))
  rw [parabolicCylinderW_def, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  convert h using 2 with n
  ring

end Real
