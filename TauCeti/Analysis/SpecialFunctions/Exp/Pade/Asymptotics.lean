/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Padé approximants of the exponential near the origin

Let `p / q` be the `[m/n]` Padé approximant of `eᶻ` and `N = m + n`. Perron's remainder
`N! (eʷ q(w) - p(w)) = (-1)ⁿ w^(N + 1) ∫₀¹ uⁿ (1 - u)ᵐ e^(u w) du` is governed by two functions of
`w`, and both are exponentials up to a relative error of order `|w|² / N`:

* the denominator `q(w)` is close to `e^(-ν w)`, `ν = n / N`: the coefficient of `(-w)ʲ / j!` in `q`
  is `n (n - 1) ⋯ (n - j + 1) / (N (N - 1) ⋯ (N - j + 1))`, which differs from `νʲ` by at most
  `j (j - 1) / (2 N)`, so `|q(w) - e^(-ν w)| ≤ |w|² e^|w| / (2 N)`;
* the remainder integral is close to `B e^(μ w)`, where `B = n! m! / (N + 1)!` is its value at
  `w = 0` and `μ = (n + 1) / (N + 2)` is the mean of the Beta weight `uⁿ (1 - u)ᵐ / B`: since
  `|e^ζ - 1 - ζ| ≤ |ζ|²` for `|ζ| ≤ 1`, the difference is at most `B e^(μ Re w) |w|²` times the
  variance `(n + 1) (m + 1) / ((N + 2)² (N + 3)) ≤ 1 / (4 (N + 3))` of that weight.

These estimates are the analytic input of Meinardus's asymptotics for the error of best rational
approximation of `eˣ` on `[-1, 1]`.

## Main statements

* `TauCeti.norm_eval_padeDen_sub_exp_le`: `|q(w) - e^(-ν w)| ≤ |w|² e^|w| / (2 N)`.
* `TauCeti.norm_integral_pow_mul_one_sub_pow_mul_exp_sub_le`: for `|w| ≤ 1`, the remainder
  integral is within `B e^(μ Re w) |w|² / (4 (N + 3))` of `B e^(μ w)`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5A, Lemma 5.2, p. 139.
-/

public section

noncomputable section

open Complex Finset Polynomial
open scoped Nat

namespace TauCeti

/-! ### The denominator -/

/-- The factor `(n - j) / (m + n - j)` of a ratio of falling factorials lies in `[ν - j / N, ν]`,
where `N = m + n` and `ν = n / N`. -/
private theorem natCast_sub_div_natCast_sub_bounds (m n j : ℕ) :
    0 ≤ ((n - j : ℕ) : ℝ) / ((m + n - j : ℕ) : ℝ) ∧
      ((n - j : ℕ) : ℝ) / ((m + n - j : ℕ) : ℝ) ≤ (n : ℝ) / (m + n) ∧
      (n : ℝ) / (m + n) - ((n - j : ℕ) : ℝ) / ((m + n - j : ℕ) : ℝ) ≤ j / (m + n) := by
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hN
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp
  have hN' : (0 : ℝ) < m + n := by exact_mod_cast hN
  rcases lt_or_ge j n with hjn | hjn
  · have hj : (j : ℝ) < n := by exact_mod_cast hjn
    have hNj : (0 : ℝ) < m + n - j := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hy : ((n - j : ℕ) : ℝ) / ((m + n - j : ℕ) : ℝ) = (n - j) / (m + n - j) := by
      rw [Nat.cast_sub hjn.le, Nat.cast_sub (by omega), Nat.cast_add]
    have hdiff : (n : ℝ) / (m + n) - (n - j) / (m + n - j) = j * m / ((m + n) * (m + n - j)) := by
      field_simp
      ring
    rw [hy]
    refine ⟨div_nonneg (by linarith) hNj.le, ?_, ?_⟩
    · have : 0 ≤ (n : ℝ) / (m + n) - (n - j) / (m + n - j) := by rw [hdiff]; positivity
      linarith
    · rw [hdiff, div_le_div_iff₀ (by positivity) hN']
      have : (m : ℝ) ≤ m + n - j := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ j * (m + n))]
  · rw [Nat.sub_eq_zero_of_le hjn, Nat.cast_zero, zero_div, sub_zero]
    exact ⟨le_rfl, by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hjn) hN'.le⟩

/-- The ratio of falling factorials `n (n - 1) ⋯ (n - j + 1) / (N (N - 1) ⋯ (N - j + 1))` lies
between `0` and `νʲ`, `ν = n / N`, and differs from `νʲ` by at most `j (j - 1) / (2 N)`. -/
private theorem descFactorial_div_descFactorial_bounds (m n j : ℕ) :
    0 ≤ (n.descFactorial j : ℝ) / ((m + n).descFactorial j) ∧
      (n.descFactorial j : ℝ) / ((m + n).descFactorial j) ≤ ((n : ℝ) / (m + n)) ^ j ∧
      ((n : ℝ) / (m + n)) ^ j - (n.descFactorial j : ℝ) / ((m + n).descFactorial j) ≤
        j * (j - 1) / (2 * (m + n)) := by
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hN
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    rcases j with _ | j <;> simp
  set ν : ℝ := (n : ℝ) / (m + n) with hν
  have hN' : (0 : ℝ) < m + n := by exact_mod_cast hN
  have hν₀ : 0 ≤ ν := by positivity
  have hν₁ : ν ≤ 1 := by rw [hν, div_le_one hN']; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h₀, h₁, h₂⟩ := ih
    obtain ⟨hy₀, hy₁, hy₂⟩ := natCast_sub_div_natCast_sub_bounds m n j
    set x : ℝ := (n.descFactorial j : ℝ) / ((m + n).descFactorial j)
    set y : ℝ := ((n - j : ℕ) : ℝ) / ((m + n - j : ℕ) : ℝ)
    have hxy : (n.descFactorial (j + 1) : ℝ) / ((m + n).descFactorial (j + 1)) = x * y := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, mul_comm]
    rw [hxy]
    refine ⟨mul_nonneg h₀ hy₀, ?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul h₁ hy₁ hy₀ (pow_nonneg hν₀ _)
    · have hνj : ν ^ j ≤ 1 := pow_le_one₀ hν₀ hν₁
      have hsplit : ν ^ (j + 1) - x * y = ν ^ j * (ν - y) + y * (ν ^ j - x) := by ring
      have h3 : ν ^ j * (ν - y) ≤ j / (m + n) :=
        (mul_le_of_le_one_left (by linarith) hνj).trans hy₂
      have h4 : y * (ν ^ j - x) ≤ ν ^ j - x :=
        mul_le_of_le_one_left (by linarith) (hy₁.trans hν₁)
      rw [hsplit]
      calc _ ≤ (j : ℝ) / (m + n) + j * (j - 1) / (2 * (m + n)) := by linarith
        _ = ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) - 1) / (2 * (m + n)) := by
          push_cast
          field_simp
          ring

/-- The coefficients of `q` as falling factorial ratios: `q(w) = ∑ⱼ (x_j / j!) (-w)ʲ` with
`x_j = n (n - 1) ⋯ (n - j + 1) / (N (N - 1) ⋯ (N - j + 1))`. -/
private theorem eval_padeDen_eq_sum (m n : ℕ) (w : ℂ) :
    (padeDen m n).eval w = ∑ j ∈ range (n + 1),
      (((n.descFactorial j : ℝ) / ((m + n).descFactorial j) / j ! : ℝ) : ℂ) * (-w) ^ j := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_padeDen_le m n))]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hjN : j ≤ m + n := hjn.trans (Nat.le_add_left n m)
  have hn := Nat.factorial_mul_descFactorial hjn
  have hN := Nat.factorial_mul_descFactorial hjN
  simp only [coeff_padeDen, hjn, ↓reduceIte]
  rw [neg_pow, ← hn, ← hN]
  push_cast
  field_simp
  ring

/-- `∑ⱼ j (j - 1) tʲ / j! = t² eᵗ`. -/
private theorem hasSum_mul_sub_one_mul_pow_div_factorial (t : ℝ) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (j - 1) * t ^ j / j !) (t ^ 2 * Real.exp t) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, zero_mul,
    sub_self, mul_zero, zero_div, zero_add, sub_zero]
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (t ^ 2)
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun fun k ↦ ?_
  have : (k ! : ℝ) ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

/-- **The Padé denominator of the exponential is close to `e^(-ν w)`**: for the `[m/n]` Padé
approximant of `eᶻ` and `ν = n / (m + n)`,
`|q(w) - e^(-ν w)| ≤ |w|² e^|w| / (2 (m + n))` for every complex `w`. -/
theorem norm_eval_padeDen_sub_exp_le (m n : ℕ) (w : ℂ) :
    ‖(padeDen m n).eval w - exp (-(((n : ℝ) / (m + n) : ℝ) : ℂ) * w)‖ ≤
      ‖w‖ ^ 2 * Real.exp ‖w‖ / (2 * (m + n)) := by
  set ν : ℝ := (n : ℝ) / (m + n)
  set x : ℕ → ℝ := fun j ↦ (n.descFactorial j : ℝ) / ((m + n).descFactorial j)
  -- both sides as power series in `-w`
  have hq : HasSum (fun j : ℕ ↦ ((x j / j ! : ℝ) : ℂ) * (-w) ^ j) ((padeDen m n).eval w) := by
    rw [eval_padeDen_eq_sum]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    have : n.descFactorial j = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.2 (by simpa [Nat.lt_succ_iff] using hj)
    simp [x, this]
  have he : HasSum (fun j : ℕ ↦ ((ν ^ j / j ! : ℝ) : ℂ) * (-w) ^ j) (exp (-(ν : ℂ) * w)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-(ν : ℂ) * w)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun j ↦ ?_
    push_cast
    rw [neg_mul, ← mul_neg, mul_pow]
    ring
  have hb := (hasSum_mul_sub_one_mul_pow_div_factorial ‖w‖).div_const (2 * (m + n))
  refine (hq.sub he).norm_le_of_bounded hb fun j ↦ ?_
  obtain ⟨-, -, h⟩ := descFactorial_div_descFactorial_bounds m n j
  have hj : (0 : ℝ) < j ! := by positivity
  rw [← sub_mul, ← ofReal_sub, norm_mul, norm_real, norm_pow, norm_neg, Real.norm_eq_abs,
    ← sub_div, abs_div, abs_of_pos hj, abs_sub_comm, abs_of_nonneg (by
      linarith [(descFactorial_div_descFactorial_bounds m n j).2.1])]
  calc (ν ^ j - x j) / j ! * ‖w‖ ^ j ≤ j * (j - 1) / (2 * (m + n)) / j ! * ‖w‖ ^ j := by
        gcongr
    _ = _ := by ring

/-! ### The remainder integral -/

/-- The recursion `J_(n + 1) = (n + 1) / (m + n + 2) J_n` of the Beta integrals
`J_a = ∫₀¹ uᵃ (1 - u)ᵐ du`. -/
private theorem integral_pow_succ_mul_one_sub_pow (m n : ℕ) :
    (∫ u in (0 : ℝ)..1, u ^ (n + 1) * (1 - u) ^ m) =
      (n + 1) / (m + n + 2) * ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m := by
  rw [integral_pow_mul_one_sub_pow, integral_pow_mul_one_sub_pow,
    show n + 1 + m + 1 = (n + m + 1) + 1 by omega, Nat.factorial_succ (n + m + 1),
    Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- The mean of the Beta weight `uⁿ (1 - u)ᵐ` on `[0, 1]` is `(n + 1) / (m + n + 2)`. -/
private theorem integral_pow_mul_one_sub_pow_mul_sub_mean (m n : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * (u - (n + 1) / (m + n + 2)) = 0 := by
  have hfun : (fun u : ℝ ↦ u ^ n * (1 - u) ^ m * (u - (n + 1) / (m + n + 2))) =
      fun u : ℝ ↦ u ^ (n + 1) * (1 - u) ^ m - (n + 1) / (m + n + 2) * (u ^ n * (1 - u) ^ m) := by
    ext u
    ring
  rw [hfun, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_pow_succ_mul_one_sub_pow, sub_self]

/-- The variance of the Beta weight `uⁿ (1 - u)ᵐ` on `[0, 1]` is
`(n + 1) (m + 1) / ((m + n + 2)² (m + n + 3)) ≤ 1 / (4 (m + n + 3))` times its mass
`n! m! / (m + n + 1)!`. -/
private theorem integral_pow_mul_one_sub_pow_mul_sub_mean_sq_le (m n : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * (u - (n + 1) / (m + n + 2)) ^ 2 ≤
      (n ! * m ! / (m + n + 1)! : ℝ) / (4 * (m + n + 3)) := by
  set μ : ℝ := (n + 1) / (m + n + 2) with hμ
  set J : ℕ → ℝ := fun a ↦ ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ m
  have hJ₀ : J n = n ! * m ! / (m + n + 1)! := by
    simp only [J, integral_pow_mul_one_sub_pow, add_comm n m]
  have hJ₁ : J (n + 1) = μ * J n := integral_pow_succ_mul_one_sub_pow m n
  have hJ₂ : J (n + 2) = (n + 2) / (m + n + 3) * J (n + 1) := by
    have h := integral_pow_succ_mul_one_sub_pow m (n + 1)
    push_cast at h
    simp only [J, h]
    ring_nf
  have hsplit : ∫ u in (0 : ℝ)..1, u ^ n * (1 - u) ^ m * (u - μ) ^ 2 =
      J (n + 2) - 2 * μ * J (n + 1) + μ ^ 2 * J n := by
    have hfun : (fun u : ℝ ↦ u ^ n * (1 - u) ^ m * (u - μ) ^ 2) = fun u : ℝ ↦
        u ^ (n + 2) * (1 - u) ^ m - 2 * μ * (u ^ (n + 1) * (1 - u) ^ m) +
          μ ^ 2 * (u ^ n * (1 - u) ^ m) := by
      ext u
      ring
    rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have heq : J (n + 2) - 2 * μ * J (n + 1) + μ ^ 2 * J n =
      J n * ((n + 1) * (m + 1) / ((m + n + 2) ^ 2 * (m + n + 3))) := by
    rw [hJ₂, hJ₁, hμ]
    field_simp
    ring
  rw [hsplit, heq, hJ₀, div_eq_mul_one_div (_ / _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - m), (m.cast_nonneg : (0 : ℝ) ≤ m),
    (n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The first-order Taylor remainder of `u ↦ e^(u w)` at `u = μ`: if `|u - μ| |w| ≤ 1`, then
`|e^(u w) - e^(μ w) - (u - μ) w e^(μ w)| ≤ e^(μ Re w) |w|² (u - μ)²`. -/
private theorem norm_exp_mul_sub_exp_mul_sub_le {u μ : ℝ} {w : ℂ} (h : |u - μ| * ‖w‖ ≤ 1) :
    ‖exp (u * w) - exp (μ * w) - ((u - μ : ℝ) : ℂ) * (w * exp (μ * w))‖ ≤
      Real.exp (μ * w.re) * ‖w‖ ^ 2 * (u - μ) ^ 2 := by
  have hζ : ‖((u - μ : ℝ) : ℂ) * w‖ ≤ 1 := by rwa [norm_mul, norm_real, Real.norm_eq_abs]
  have hfac : exp (u * w) - exp (μ * w) - ((u - μ : ℝ) : ℂ) * (w * exp (μ * w)) =
      exp (μ * w) * (exp (((u - μ : ℝ) : ℂ) * w) - 1 - ((u - μ : ℝ) : ℂ) * w) := by
    rw [mul_sub, mul_sub, mul_one, ← exp_add]
    push_cast
    ring_nf
  have hre : (((μ : ℝ) : ℂ) * w).re = μ * w.re := by simp
  rw [hfac, norm_mul, norm_exp, hre]
  calc Real.exp (μ * w.re) * ‖exp (((u - μ : ℝ) : ℂ) * w) - 1 - ((u - μ : ℝ) : ℂ) * w‖
      ≤ Real.exp (μ * w.re) * ‖((u - μ : ℝ) : ℂ) * w‖ ^ 2 := by
        gcongr
        exact norm_exp_sub_one_sub_id_le hζ
    _ = _ := by
        rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring

/-- **The remainder integral of the Padé approximants is close to an exponential**: for
`|w| ≤ 1`, with `B = n! m! / (m + n + 1)!` and `μ = (n + 1) / (m + n + 2)`,
`|∫₀¹ uⁿ (1 - u)ᵐ e^(u w) du - B e^(μ w)| ≤ B e^(μ Re w) |w|² / (4 (m + n + 3))`. -/
theorem norm_integral_pow_mul_one_sub_pow_mul_exp_sub_le (m n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w)) -
        ((n ! * m ! / (m + n + 1)! : ℝ) : ℂ) * exp ((((n + 1) / (m + n + 2) : ℝ) : ℂ) * w)‖ ≤
      n ! * m ! / (m + n + 1)! * Real.exp ((n + 1) / (m + n + 2) * w.re) * ‖w‖ ^ 2 /
        (4 * (m + n + 3)) := by
  have hmean := integral_pow_mul_one_sub_pow_mul_sub_mean m n
  have hvar := integral_pow_mul_one_sub_pow_mul_sub_mean_sq_le m n
  set μ : ℝ := (n + 1) / (m + n + 2) with hμ
  set B : ℝ := n ! * m ! / (m + n + 1)! with hB
  set E : ℝ := Real.exp (μ * w.re) with hE
  have hμ₀ : 0 ≤ μ := by positivity
  have hμ₁ : μ ≤ 1 := by
    rw [hμ, div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  -- the integrand minus its first-order Taylor polynomial at the mean `u = μ`
  set D : ℝ → ℂ := fun u ↦ ((u ^ n * (1 - u) ^ m : ℝ) : ℂ) *
    (exp (u * w) - exp (μ * w) - ((u - μ : ℝ) : ℂ) * (w * exp (μ * w)))
  have hD : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w)) -
      (B : ℂ) * exp (μ * w) = ∫ u in (0 : ℝ)..1, D u := by
    have hfun : (fun u ↦ D u) = fun u : ℝ ↦ (u : ℂ) ^ n * (1 - (u : ℂ)) ^ m * exp (u * w) -
        ((u ^ n * (1 - u) ^ m : ℝ) : ℂ) * exp (μ * w) -
        ((u ^ n * (1 - u) ^ m * (u - μ) : ℝ) : ℂ) * (w * exp (μ * w)) := by
      ext u
      simp only [D]
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_sub
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
        (Continuous.intervalIntegrable (by fun_prop) _ _))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hmean, ofReal_zero,
      zero_mul, sub_zero, integral_pow_mul_one_sub_pow, hB, add_comm n m]
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖D u‖ ≤ E * ‖w‖ ^ 2 * (u ^ n * (1 - u) ^ m * (u - μ) ^ 2) := by
    rintro u ⟨hu₀, hu₁⟩
    have hW : 0 ≤ u ^ n * (1 - u) ^ m := mul_nonneg (pow_nonneg hu₀ _) (pow_nonneg (by linarith) _)
    have hζ : |u - μ| * ‖w‖ ≤ 1 := by
      simpa using mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩ : |u - μ| ≤ 1) hw
        (norm_nonneg _) zero_le_one
    have h := norm_exp_mul_sub_exp_mul_sub_le hζ
    simp only [D]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
    refine (mul_le_mul_of_nonneg_left h hW).trans_eq ?_
    rw [hE]
    ring
  rw [hD]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ fun u hu ↦ hbound u (Set.Ioc_subset_Icc_self hu))
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq (by ring)

end TauCeti
