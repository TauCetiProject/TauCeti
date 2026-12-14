/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The Laplace integral of the zonal polynomials

For `n ≥ 3` the normalized zonal polynomial `ω_{n,l}` of `SO(n)` (see
`TauCeti.zonalPolynomial`) has the Laplace integral representation
`ω_{n,l}(cos ϕ) = c'_n ∫₀^π (cos ϕ + i sin ϕ cos θ)ˡ sin^{n-3} θ dθ`, with
`c'_n = Γ((n - 1)/2) / (√π Γ((n - 2)/2))`. As a consequence `|ω_{n,l}(t)| ≤ 1` on `[-1, 1]`
for every `n ≥ 2`.

The proof is elementary and does not use the measure on the sphere. Expanding the integrand
binomially, the odd powers of `cos θ` integrate to zero and the even moments of `sin^{n-3}`
are `(1/2)_j / ((n - 1)/2)_j` after normalization. This identifies the integral with the
polynomial `Σ_j C(l, 2j) ((1/2)_j / ((n - 1)/2)_j) tˡ⁻²ʲ (t² - 1)ʲ`, which agrees with
`ω_{n,l}` because both take the value `1` at `t = 1` and satisfy the same derivative relation
`ω_{n,l+1}' = ((l + 1)(l + n - 1)/(n - 1)) ω_{n+2,l}`.

## Main results

* `TauCeti.zonalPolynomial_eval_cos_eq_integral`: the Laplace integral of `ω_{n,l}`, `n ≥ 3`.
* `TauCeti.abs_zonalPolynomial_eval_le_one`: `|ω_{n,l}(t)| ≤ 1` for `|t| ≤ 1` and `n ≥ 2`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.3.2 (2), p. 47.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, (9.4.5), p. 334; the printed
  constant lacks the factor `1/√π`.

Both sources print the integrand with `- i` in place of `+ i`; the substitution `θ ↦ π - θ`
gives the sign used here.
-/

public section

noncomputable section

open Polynomial Finset Real
open scoped Nat

namespace TauCeti

/-! ### The even part of the binomial expansion -/

/-- The ratio `(1/2)_j / ((n - 1)/2)_j` of Pochhammer symbols, as a product. -/
private def laplaceCoeff (n j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((2 * i + 1 : ℝ) / (2 * i + n - 1))

private theorem laplaceCoeff_zero (n : ℕ) : laplaceCoeff n 0 = 1 := by
  simp [laplaceCoeff]

private theorem laplaceCoeff_succ (n j : ℕ) :
    laplaceCoeff n (j + 1) = laplaceCoeff n j * ((2 * j + 1 : ℝ) / (2 * j + n - 1)) := by
  rw [laplaceCoeff, laplaceCoeff, prod_range_succ]

private theorem laplaceCoeff_mul_sub_one {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    laplaceCoeff n j * ((n : ℝ) - 1) = laplaceCoeff (n + 2) j * (2 * j + n - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction j with
  | zero => simp [laplaceCoeff_zero]
  | succ j ih =>
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have h₁ : (2 * j + n - 1 : ℝ) ≠ 0 := by linarith
    have h₂ : (2 * j + (n + 2 : ℕ) - 1 : ℝ) ≠ 0 := by push_cast; linarith
    rw [laplaceCoeff_succ, laplaceCoeff_succ, mul_right_comm, ih]
    field_simp
    push_cast
    ring

/-- The polynomial `Σ_j C(l, 2j) ((1/2)_j / ((n - 1)/2)_j) X^{l - 2j} (X² - 1)^j`. -/
private def laplacePoly (n l : ℕ) : ℝ[X] :=
  ∑ j ∈ range (l + 1),
    C ((l.choose (2 * j) : ℝ) * laplaceCoeff n j) * (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j)

private theorem laplacePoly_eval_one (n l : ℕ) : (laplacePoly n l).eval 1 = 1 := by
  rw [laplacePoly, eval_finsetSum, sum_range_succ']
  simp [laplaceCoeff_zero]

/-- The coefficient recursion behind `derivative_laplacePoly`. -/
private theorem laplaceCoeff_choose_add (n : ℕ) (hn : 2 ≤ n) (l j : ℕ) :
    ((l + 1).choose (2 * j) : ℝ) * laplaceCoeff n j * ((l + 1 - 2 * j : ℕ) : ℝ) +
      ((l + 1).choose (2 * (j + 1)) : ℝ) * laplaceCoeff n (j + 1) * (2 * ((j + 1 : ℕ) : ℝ)) =
    ((l : ℝ) + 1) * ((l : ℝ) + n - 1) / ((n : ℝ) - 1) *
      ((l.choose (2 * j) : ℝ) * laplaceCoeff (n + 2) j) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  have hD : (2 * j + n - 1 : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hr : laplaceCoeff (n + 2) j = laplaceCoeff n j * ((n : ℝ) - 1) / (2 * j + n - 1) :=
    eq_div_of_mul_eq hD (laplaceCoeff_mul_sub_one hn j).symm
  have e1 : ((l.choose (2 * j) : ℕ) : ℝ) * (l + 1) =
      ((l + 1).choose (2 * j) : ℕ) * ((l + 1 - 2 * j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq l (2 * j)
  have e2 : ((l : ℝ) + 1) * (l.choose (2 * j + 1) : ℕ) =
      ((l + 1).choose (2 * (j + 1)) : ℕ) * ((2 * j + 1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq l (2 * j + 1)
  have e3 : ((l.choose (2 * j + 1) : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) =
      (l.choose (2 * j) : ℕ) * ((l - 2 * j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq l (2 * j)
  simp only [laplaceCoeff_succ, hr]
  rcases le_or_gt (2 * j) l with hjl | hjl
  · rw [Nat.cast_sub hjl] at e3
    push_cast at e1 e2 e3 ⊢
    field_simp
    linear_combination -(laplaceCoeff n j * (2 * j + n - 1)) * e1 -
      laplaceCoeff n j * (2 * j + 1) * e2 + ((l : ℝ) + 1) * laplaceCoeff n j * e3
  · rw [Nat.choose_eq_zero_of_lt hjl] at e1 ⊢
    rw [Nat.choose_eq_zero_of_lt (by omega : l < 2 * j + 1)] at e2
    push_cast at e1 e2 ⊢
    linear_combination -laplaceCoeff n j * e1 -
      laplaceCoeff n j * (2 * j + 1) / (2 * j + n - 1) * e2

private theorem derivative_laplacePoly {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    derivative (laplacePoly n (l + 1)) =
      C (((l : ℝ) + 1) * ((l : ℝ) + n - 1) / ((n : ℝ) - 1)) * laplacePoly (n + 2) l := by
  set c : ℕ → ℝ := fun j ↦ ((l + 1).choose (2 * j) : ℝ) * laplaceCoeff n j with hc
  have hterm (j : ℕ) : derivative (X ^ (l + 1 - 2 * j) * (X ^ 2 - 1) ^ j : ℝ[X]) =
      C ((l + 1 - 2 * j : ℕ) : ℝ) * (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j) +
        C (2 * (j : ℝ)) * (X ^ (l + 1 - 2 * j + 1) * (X ^ 2 - 1) ^ (j - 1)) := by
    rw [derivative_mul, derivative_X_pow, derivative_pow, derivative_sub, derivative_X_pow,
      derivative_one, show l + 1 - 2 * j - 1 = l - 2 * j by omega, C_mul]
    simp only [map_natCast, C_ofNat]
    ring
  have hshift (j : ℕ) : C (c (j + 1) * (2 * ((j + 1 : ℕ) : ℝ))) *
      (X ^ (l + 1 - 2 * (j + 1) + 1) * (X ^ 2 - 1) ^ (j + 1 - 1)) =
        C (c (j + 1) * (2 * ((j + 1 : ℕ) : ℝ))) * (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j) := by
    by_cases hj : 2 * (j + 1) ≤ l + 1
    · rw [show l + 1 - 2 * (j + 1) + 1 = l - 2 * j by omega, Nat.add_sub_cancel]
    · have h0 : c (j + 1) = 0 := by
        simp only [hc, Nat.choose_eq_zero_of_lt (by omega : l + 1 < 2 * (j + 1)), Nat.cast_zero,
          zero_mul]
      rw [h0, zero_mul, C_0, zero_mul, zero_mul]
  have hcoef := laplaceCoeff_choose_add n hn l
  have h1 : ∑ j ∈ range (l + 1 + 1), C (c j * ((l + 1 - 2 * j : ℕ) : ℝ)) *
      (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j) = ∑ j ∈ range (l + 1),
        C (c j * ((l + 1 - 2 * j : ℕ) : ℝ)) * (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j) := by
    rw [sum_range_succ, show l + 1 - 2 * (l + 1) = 0 by omega, Nat.cast_zero, mul_zero, C_0,
      zero_mul, add_zero]
  have h2 : ∑ j ∈ range (l + 1 + 1), C (c j * (2 * (j : ℝ))) *
      (X ^ (l + 1 - 2 * j + 1) * (X ^ 2 - 1) ^ (j - 1)) = ∑ j ∈ range (l + 1),
        C (c (j + 1) * (2 * ((j + 1 : ℕ) : ℝ))) * (X ^ (l - 2 * j) * (X ^ 2 - 1) ^ j) := by
    rw [sum_range_succ', Nat.cast_zero, mul_zero, mul_zero, C_0, zero_mul, add_zero]
    exact sum_congr rfl fun j _ ↦ hshift j
  have hCC (a b : ℝ) (p : ℝ[X]) : C a * (C b * p) = C (a * b) * p := by rw [C_mul, mul_assoc]
  rw [laplacePoly, laplacePoly, derivative_sum, Finset.mul_sum]
  simp only [derivative_C_mul, hterm, mul_add, sum_add_distrib, hCC]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← add_mul, ← C_add, hcoef]

/-- The zonal polynomial is the even part of the binomial expansion of `(t + √(t² - 1))ˡ`,
weighted by `(1/2)_j / ((n - 1)/2)_j`. -/
private theorem zonalPolynomial_eq_laplacePoly {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    zonalPolynomial n l = laplacePoly n l := by
  induction l generalizing n with
  | zero => simp [zonalPolynomial_zero_right, laplacePoly, laplaceCoeff_zero]
  | succ l ih =>
    obtain ⟨c, hc⟩ : ∃ c, zonalPolynomial n (l + 1) - laplacePoly n (l + 1) = C c := by
      refine ⟨_, eq_C_of_derivative_eq_zero ?_⟩
      rw [derivative_sub, derivative_zonalPolynomial, derivative_laplacePoly hn,
        ih (by omega : 2 ≤ n + 2), sub_self]
    have h1 := congrArg (eval 1) hc
    rw [eval_sub, zonalPolynomial_eval_one, laplacePoly_eval_one, sub_self, eval_C] at h1
    rw [← sub_eq_zero, hc, ← h1, C_0]

/-! ### The trigonometric moments -/

/-- The odd cosine moments of `sin^m` on `[0, π]` vanish. -/
private theorem integral_cos_pow_odd_mul_sin_pow (m j : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j + 1) * sin θ ^ m = 0 := by
  simp_rw [mul_comm (cos _ ^ _)]
  rw [integral_sin_pow_mul_cos_pow_odd, sin_zero, sin_pi, intervalIntegral.integral_same]

/-- The reduction formula `(m + 2j + 2) ∫ cos^{2j+2} sin^m = (2j + 1) ∫ cos^{2j} sin^m` on
`[0, π]`. -/
private theorem integral_cos_pow_even_mul_sin_pow_succ (m j : ℕ) :
    ((m : ℝ) + 2 * j + 2) * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * (j + 1)) * sin θ ^ m =
      (2 * j + 1) * ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j) * sin θ ^ m := by
  have hderiv (θ : ℝ) : HasDerivAt (fun θ ↦ cos θ ^ (2 * j + 1) * sin θ ^ (m + 1))
      ((m + 1) * (cos θ ^ (2 * (j + 1)) * sin θ ^ m) -
        (2 * j + 1) * (cos θ ^ (2 * j) * sin θ ^ m - cos θ ^ (2 * (j + 1)) * sin θ ^ m)) θ := by
    convert ((hasDerivAt_cos θ).pow (2 * j + 1)).mul ((hasDerivAt_sin θ).pow (m + 1)) using 1
    have h := sin_sq_add_cos_sq θ
    push_cast
    simp only [Pi.pow_apply, pow_succ, pow_mul]
    linear_combination (2 * (j : ℝ) + 1) * (cos θ ^ 2) ^ j * sin θ ^ m * h
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun θ _ ↦ hderiv θ) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero] at hint
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub] at hint
  · linear_combination hint
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- `∫₀^π sin^m = √π Γ((m + 1)/2) / Γ((m + 2)/2)`, in multiplied-out form. -/
private theorem integral_sin_pow_mul_Gamma (m : ℕ) :
    (∫ θ in (0 : ℝ)..π, sin θ ^ m) * Gamma (((m : ℝ) + 2) / 2) =
      √π * Gamma (((m : ℝ) + 1) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    norm_num [Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le]
  | one =>
    rw [show (((1 : ℕ) : ℝ) + 2) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    norm_num [integral_sin]
    ring
  | more m ih _ =>
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [integral_sin_pow, sin_zero, sin_pi, show (((m + 2 : ℕ) : ℝ) + 2) / 2 =
      ((m : ℝ) + 2) / 2 + 1 by push_cast; ring, show (((m + 2 : ℕ) : ℝ) + 1) / 2 =
      ((m : ℝ) + 1) / 2 + 1 by push_cast; ring, Gamma_add_one (by positivity),
      Gamma_add_one (by positivity)]
    simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, zero_div, zero_add]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [mul_left_comm √π, ← ih]
    field_simp

/-- The normalized even cosine moments of `sin^{n-3}` on `[0, π]` are `(1/2)_j / ((n - 1)/2)_j`. -/
private theorem mul_integral_cos_pow_even_mul_sin_pow {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Gamma (((n : ℝ) - 1) / 2) / (√π * Gamma (((n : ℝ) - 2) / 2)) *
        ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j) * sin θ ^ (n - 3) = laplaceCoeff n j := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 3 : ℕ) : ℝ) = n - 3 := by rw [Nat.cast_sub hn]; norm_num
  induction j with
  | zero =>
    have h := integral_sin_pow_mul_Gamma (n - 3)
    rw [hcast, show ((n : ℝ) - 3 + 2) / 2 = ((n : ℝ) - 1) / 2 by ring,
      show ((n : ℝ) - 3 + 1) / 2 = ((n : ℝ) - 2) / 2 by ring] at h
    have : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have h2 : Gamma (((n : ℝ) - 2) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have hpi : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    simp only [mul_zero, pow_zero, one_mul, laplaceCoeff_zero]
    field_simp
    linear_combination h
  | succ j ih =>
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have hD : (2 * j + n - 1 : ℝ) ≠ 0 := by linarith
    have hred := integral_cos_pow_even_mul_sin_pow_succ (n - 3) j
    rw [hcast, show (n : ℝ) - 3 + 2 * j + 2 = 2 * j + n - 1 by ring] at hred
    have hW : ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * (j + 1)) * sin θ ^ (n - 3) =
        (2 * j + 1) * (∫ θ in (0 : ℝ)..π, cos θ ^ (2 * j) * sin θ ^ (n - 3)) / (2 * j + n - 1) :=
      eq_div_of_mul_eq hD (by linear_combination hred)
    rw [laplaceCoeff_succ, ← ih, hW]
    ring

/-- A finite sum whose odd terms vanish, and whose terms vanish beyond `l`, is the sum of its even
terms. -/
private theorem sum_range_eq_sum_range_two_mul (f : ℕ → ℂ) (l : ℕ)
    (hodd : ∀ j, f (2 * j + 1) = 0) (hlarge : ∀ k, l < k → f k = 0) :
    ∑ k ∈ range (l + 1), f k = ∑ j ∈ range (l + 1), f (2 * j) := by
  have h2 (N : ℕ) : ∑ k ∈ range (2 * N), f k = ∑ j ∈ range N, f (2 * j) := by
    induction N with
    | zero => simp
    | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        ih, hodd, add_zero, sum_range_succ]
  rw [← h2]
  exact sum_subset (range_subset_range.2 (by omega)) fun k hk hk' ↦
    hlarge k (by simp only [mem_range] at hk hk'; omega)

/-! ### The Laplace integral -/

/-- **The Laplace integral of the zonal polynomial.** For `n ≥ 3`,
`ω_{n,l}(cos ϕ) = c'_n ∫₀^π (cos ϕ + i sin ϕ cos θ)ˡ sin^{n-3} θ dθ` with
`c'_n = Γ((n - 1)/2) / (√π Γ((n - 2)/2))`. -/
theorem zonalPolynomial_eval_cos_eq_integral {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (ϕ : ℝ) :
    (((zonalPolynomial n l).eval (cos ϕ) : ℝ) : ℂ) =
      ((Gamma (((n : ℝ) - 1) / 2) / (√π * Gamma (((n : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..π, ((cos ϕ : ℂ) + Complex.I * sin ϕ * cos θ) ^ l *
          ((sin θ ^ (n - 3) : ℝ) : ℂ) := by
  set κ := Gamma (((n : ℝ) - 1) / 2) / (√π * Gamma (((n : ℝ) - 2) / 2))
  have hexp (θ : ℝ) : ((cos ϕ : ℂ) + Complex.I * sin ϕ * cos θ) ^ l * ((sin θ ^ (n - 3) : ℝ) : ℂ) =
      ∑ k ∈ range (l + 1), (Complex.I * sin ϕ) ^ k * (cos ϕ : ℂ) ^ (l - k) * (l.choose k : ℂ) *
        ((cos θ ^ k * sin θ ^ (n - 3) : ℝ) : ℂ) := by
    rw [add_comm, add_pow, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
    apply Continuous.intervalIntegrable; fun_prop]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [Finset.mul_sum, sum_range_eq_sum_range_two_mul _ l (fun j ↦ by
      rw [integral_cos_pow_odd_mul_sin_pow, Complex.ofReal_zero, mul_zero, mul_zero])
    (fun k hk ↦ by rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, zero_mul, mul_zero]),
    zonalPolynomial_eq_laplacePoly (by omega), laplacePoly, eval_finsetSum]
  push_cast
  refine sum_congr rfl fun j _ ↦ ?_
  have hW := congrArg (fun x : ℝ ↦ (x : ℂ)) (mul_integral_cos_pow_even_mul_sin_pow hn j)
  have hs : (Complex.I * Complex.sin ϕ) ^ 2 = Complex.cos ϕ ^ 2 - 1 := by
    rw [mul_pow, Complex.I_sq, Complex.sin_sq]
    ring
  simp only [Complex.ofReal_mul] at hW
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  push_cast
  rw [← hW, pow_mul, hs]
  ring

/-- **The zonal polynomials are bounded by one on `[-1, 1]`.** -/
theorem abs_zonalPolynomial_eval_le_one {n : ℕ} (hn : 2 ≤ n) (l : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(zonalPolynomial n l).eval t| ≤ 1 := by
  obtain ⟨ϕ, rfl⟩ : ∃ ϕ, cos ϕ = t := ⟨arccos t, cos_arccos (abs_le.1 ht).1 (abs_le.1 ht).2⟩
  rcases hn.eq_or_lt with rfl | hn
  · rw [zonalPolynomial_two, Chebyshev.T_real_cos]
    exact abs_cos_le_one _
  have hκ := mul_integral_cos_pow_even_mul_sin_pow (n := n) hn 0
  rw [mul_zero, laplaceCoeff_zero] at hκ
  set κ := Gamma (((n : ℝ) - 1) / 2) / (√π * Gamma (((n : ℝ) - 2) / 2))
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ0 : 0 ≤ κ := div_nonneg (Gamma_pos_of_pos (by linarith)).le
    (mul_nonneg (sqrt_nonneg _) (Gamma_pos_of_pos (by linarith)).le)
  have hle : ‖∫ θ in (0 : ℝ)..π, ((cos ϕ : ℂ) + Complex.I * sin ϕ * cos θ) ^ l *
      ((sin θ ^ (n - 3) : ℝ) : ℂ)‖ ≤ ∫ θ in (0 : ℝ)..π, cos θ ^ 0 * sin θ ^ (n - 3) := by
    refine intervalIntegral.norm_integral_le_of_norm_le pi_pos.le
      (Filter.Eventually.of_forall fun θ hθ ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    have hz : ‖(cos ϕ : ℂ) + Complex.I * sin ϕ * cos θ‖ ≤ 1 := by
      rw [show (cos ϕ : ℂ) + Complex.I * sin ϕ * cos θ = ⟨cos ϕ, sin ϕ * cos θ⟩ by
        apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin],
        Complex.norm_def, sqrt_le_one]
      simp only [Complex.normSq_mk]
      nlinarith [sin_sq_add_cos_sq ϕ, sin_sq_add_cos_sq θ, sq_nonneg (sin ϕ * sin θ)]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hsin _), pow_zero,
      one_mul]
    exact mul_le_of_le_one_left (pow_nonneg hsin _) (pow_le_one₀ (norm_nonneg _) hz)
  have h := congrArg norm (zonalPolynomial_eval_cos_eq_integral hn l ϕ)
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0] at h
  rw [← Real.norm_eq_abs, h, ← hκ]
  exact mul_le_mul_of_nonneg_left hle hκ0

end TauCeti
