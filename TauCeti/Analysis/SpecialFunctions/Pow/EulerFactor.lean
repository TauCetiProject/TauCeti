/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Normed.Field.ProdOneSubMul
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Zeros and logarithmic derivatives of weighted Euler factors

For a base `q > 1` and `‖a‖ = 1`, every zero of the factor `1 - a q^(-s)` has real part zero.
For `q ≥ 2` and `Re s ≥ 1` its logarithmic derivative has norm at most `log q`, and for a natural
base `N ≠ 1` the reciprocal `(1 - N ^ (-s))⁻¹` differs from `1` by at most `2 * N ^ (-Re s)`;
this applies the normed-field bound `norm_inv_one_sub_sub_one_le`.
The factor `1 + n ^ (-s)` at a natural base `n` has no zero with `Re s ≠ 0`
(`Complex.one_add_natCast_cpow_neg_ne_zero`).
These estimates control finite Euler corrections uniformly in the character. The unweighted
factor also has the exact logarithmic derivative `log q / (q ^ s - 1)`; at a real argument
and a nonnegative real base, its real part is `Real.log q / (q ^ σ - 1)`.
Multiplying a function by finitely many factors `1 - a p * p ^ (-z)` adds their logarithmic
derivatives (`Complex.logDeriv_prod_one_sub_mul_cpow_neg_mul`). For `q ≥ 2` and `‖w‖ ≤ 1`, the
tail `y ∑_{k ≥ n} (w / q) ^ k` of the geometric series that expands the logarithmic derivative
at `1` of `1 - w q ^ (-s)`, divided by `log q`, is at most `2` in norm when `0 ≤ y ≤ q ^ n`
(`Complex.norm_mul_pow_div_one_sub_le`).
Finite products over nonzero natural bases of linear factors `1 - c p * p ^ e(z)` and of
quadratic factors `1 - a p * p ^ e₁(z) + c p * p ^ e₂(z)` are differentiable when the exponents are.
-/

public section

open Complex Real

namespace Complex

/-- A weighted exponential Euler factor `z ↦ 1 - a * q ^ (-z)` with `q ≠ 0` is entire. -/
@[fun_prop]
theorem differentiable_one_sub_mul_cpow_neg {q : ℂ} (hq : q ≠ 0) (a : ℂ) :
    Differentiable ℂ fun z : ℂ ↦ 1 - a * q ^ (-z) := by
  fun_prop (disch := exact Or.inl hq)

/-- The logarithmic derivative of a weighted exponential Euler factor, with total division. -/
theorem logDeriv_one_sub_mul_cpow_neg {q : ℂ} (a s : ℂ) :
    logDeriv (fun z : ℂ ↦ 1 - a * q ^ (-z)) s =
      a * q ^ (-s) * log q / (1 - a * q ^ (-s)) := by
  rw [logDeriv_apply, deriv_const_sub, deriv_const_mul_field,
    Complex.deriv_const_cpow differentiable_neg.differentiableAt, deriv_neg]
  ring

/-- A zero base is allowed for every complex coefficient and argument, with total division. -/
example (a s : ℂ) : logDeriv (fun z : ℂ ↦ 1 - a * (0 : ℂ) ^ (-z)) s = 0 := by
  simpa only [log_zero, mul_zero, zero_div] using
    logDeriv_one_sub_mul_cpow_neg (q := 0) a s

/-- An unweighted Euler factor has logarithmic derivative `log q / (q ^ s - 1)`,
with total division even when the factor vanishes. -/
theorem logDeriv_one_sub_cpow_neg (q s : ℂ) :
    logDeriv (fun z : ℂ ↦ 1 - q ^ (-z)) s = log q / (q ^ s - 1) := by
  have h := logDeriv_one_sub_mul_cpow_neg (q := q) 1 s
  simp only [one_mul] at h
  rw [h, cpow_neg]
  by_cases hq : q = 0
  · simp only [hq, log_zero, mul_zero, zero_div]
  by_cases hpow : q ^ s = 1
  · simp only [hpow, inv_one, sub_self, div_zero]
  · field_simp [cpow_ne_zero_iff.mpr (.inl hq), sub_ne_zero.mpr hpow]

/-- Multiplying a function `f`, differentiable and nonzero at `s`, by finitely many Euler factors
`1 - a p * p ^ (-z)` over nonzero natural bases `p`, none of which vanishes at `s`, adds their
logarithmic derivatives at `s` to that of `f`. -/
theorem logDeriv_prod_one_sub_mul_cpow_neg_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p ≠ 0)
    (a : ℕ → ℂ) {f : ℂ → ℂ} {s : ℂ} (hP : ∏ p ∈ S, (1 - a p * (p : ℂ) ^ (-s)) ≠ 0)
    (hf : f s ≠ 0) (hdf : DifferentiableAt ℂ f s) :
    logDeriv ((∏ p ∈ S, fun z : ℂ ↦ 1 - a p * (p : ℂ) ^ (-z)) * f) s =
      ∑ p ∈ S, logDeriv (fun z : ℂ ↦ 1 - a p * (p : ℂ) ^ (-z)) s + logDeriv f s := by
  have hdg (p : ℕ) (hp : p ∈ S) : Differentiable ℂ fun z : ℂ ↦ 1 - a p * (p : ℂ) ^ (-z) :=
    differentiable_one_sub_mul_cpow_neg (Nat.cast_ne_zero.mpr (hS p hp)) _
  have hP' : (∏ p ∈ S, fun z : ℂ ↦ 1 - a p * (p : ℂ) ^ (-z)) s ≠ 0 := by
    rwa [Finset.prod_apply]
  rw [logDeriv_mul s hP' hf ((Differentiable.finsetProd hdg) s) hdf,
    logDeriv_prod (fun p hp ↦ Finset.prod_ne_zero_iff.mp hP p hp) fun p hp ↦ hdg p hp s]

/-- At a real argument, an unweighted Euler factor with nonnegative real base has the real
logarithmic derivative `log q / (q ^ σ - 1)`, with total division. -/
theorem re_logDeriv_one_sub_ofReal_cpow_neg {q : ℝ} (hq : 0 ≤ q) (σ : ℝ) :
    (logDeriv (fun z : ℂ ↦ 1 - (q : ℂ) ^ (-z)) (σ : ℂ)).re =
      Real.log q / (q ^ σ - 1) := by
  rw [logDeriv_one_sub_cpow_neg,
    ← Complex.ofReal_cpow hq, ← Complex.ofReal_log hq, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

-- Base zero is included at every real exponent, with total division also at exponent zero.
example (σ : ℝ) :
    (logDeriv (fun z : ℂ ↦ 1 - (0 : ℂ) ^ (-z)) (σ : ℂ)).re = 0 := by
  simpa only [Complex.ofReal_zero, Real.log_zero, zero_div] using
    re_logDeriv_one_sub_ofReal_cpow_neg (q := 0) (le_refl 0) σ

/-- A weighted Euler factor with unit-modulus coefficient can vanish only on the imaginary axis. -/
theorem re_eq_zero_of_one_sub_mul_ofReal_cpow_neg_eq_zero {q : ℝ} (hq : 1 < q)
    {a s : ℂ} (ha : ‖a‖ = 1) (hz : 1 - a * (q : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have he := congrArg norm (sub_eq_zero.mp hz)
  rw [norm_one, norm_mul, ha, one_mul,
    norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q), neg_re] at he
  have hp : q ^ (-s.re) = q ^ (0 : ℝ) := by simpa using he.symm
  have h := (Real.rpow_right_inj (by linarith : 0 < q) (ne_of_gt hq)).mp hp
  linarith

/-- For a natural base `n` the factor `1 + n ^ (-s)` does not vanish off the imaginary axis. The
bases `0` and `1` are allowed: the factor is then `1` and `2`. This is the counterpart with a plus
sign of `Complex.one_sub_prime_cpow_ne_zero`. -/
theorem one_add_natCast_cpow_neg_ne_zero (n : ℕ) {s : ℂ} (hs : s.re ≠ 0) :
    1 + (n : ℂ) ^ (-s) ≠ 0 := by
  rcases n with _ | _ | n
  · have hs₀ : s ≠ 0 := fun h ↦ hs (by simp [h])
    simp [hs₀]
  · norm_num
  · refine fun h ↦ hs (re_eq_zero_of_one_sub_mul_ofReal_cpow_neg_eq_zero
      (q := ((n + 1 + 1 : ℕ) : ℝ)) (a := -1) (by norm_cast; lia) (by simp) ?_)
    rwa [neg_one_mul, sub_neg_eq_add, Complex.ofReal_natCast]

/-- On any closed half-plane inside the right half-plane, the logarithmic derivative
of a weighted Euler factor is controlled by the smallest allowed base `b`. -/
theorem norm_logDeriv_one_sub_mul_ofReal_cpow_neg_le_div {b q σ : ℝ} (hb : 1 < b)
    (hq : b ≤ q) {a s : ℂ} (ha : ‖a‖ ≤ 1) (hσ : 0 < σ) (hs : σ ≤ s.re) :
    ‖logDeriv (fun z : ℂ ↦ 1 - a * (q : ℂ) ^ (-z)) s‖ ≤ Real.log q / (b ^ σ - 1) := by
  have hq1 := hb.trans_le hq
  have hq0 := zero_lt_one.trans hq1
  have hlog := Real.log_nonneg hq1.le
  have hpow := Real.one_lt_rpow hb hσ
  let w := a * (q : ℂ) ^ (-s)
  have hw : ‖w‖ * b ^ σ ≤ 1 := by
    have hbase : b ^ σ ≤ q ^ s.re :=
      (Real.rpow_le_rpow (by linarith) hq hσ.le).trans
        (Real.rpow_le_rpow_of_exponent_le hq1.le hs)
    dsimp only [w]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hq0, neg_re, Real.rpow_neg hq0.le,
      ← div_eq_mul_inv, div_mul_eq_mul_div]
    apply (div_le_one (by positivity)).mpr
    exact (mul_le_of_le_one_left (by positivity) ha).trans hbase
  have hden : ‖w‖ * (b ^ σ - 1) ≤ ‖1 - w‖ := by
    rw [mul_sub, mul_one]
    have ht := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at ht
    exact (sub_le_sub hw le_rfl).trans ht
  rw [logDeriv_one_sub_mul_cpow_neg, norm_div, norm_mul, ← ofReal_log hq0.le,
    Complex.norm_of_nonneg hlog]
  refine div_le_of_le_mul₀ (norm_nonneg _) (div_nonneg hlog (by linarith)) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < b ^ σ - 1), mul_comm _ (Real.log q),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hden hlog

/-- For base at least two and real part at least one, the factor logarithmic derivative has norm
at most the logarithm of its base. -/
theorem norm_logDeriv_one_sub_mul_ofReal_cpow_neg_le {q : ℝ} (hq : 2 ≤ q)
    {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : 1 ≤ s.re) :
    ‖logDeriv (fun z : ℂ ↦ 1 - a * (q : ℂ) ^ (-z)) s‖ ≤ Real.log q := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    norm_logDeriv_one_sub_mul_ofReal_cpow_neg_le_div one_lt_two hq ha zero_lt_one hs

/-- For a real `q ≥ 2`, `‖w‖ ≤ 1` and `0 ≤ y ≤ q ^ n`, the tail
`y (w / q) ^ n / (1 - w / q)` of `y` times the geometric series of `w / q` is at most `2`
in norm. -/
theorem norm_mul_pow_div_one_sub_le {q : ℝ} (hq : 2 ≤ q) {w : ℂ} (hw : ‖w‖ ≤ 1) {y : ℝ}
    (hy : 0 ≤ y) {n : ℕ} (hyn : y ≤ q ^ n) :
    ‖(y : ℂ) * (w / q) ^ n / (1 - w / q)‖ ≤ 2 := by
  have hq0 : 0 < q := by linarith
  have hr : ‖w‖ / ‖(q : ℂ)‖ ≤ 1 / q := by
    rw [Complex.norm_of_nonneg hq0.le]
    exact div_le_div_of_nonneg_right hw hq0.le
  have hinv : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq
  have hden : 1 / 2 ≤ ‖1 - w / (q : ℂ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (w / q)
    rw [norm_one, norm_div] at this
    linarith
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg hy]
  refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
  calc y * (‖w‖ / ‖(q : ℂ)‖) ^ n ≤ q ^ n * (1 / q) ^ n :=
        mul_le_mul hyn (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow, mul_one_div_cancel hq0.ne', one_pow]
    _ ≤ 2 * ‖1 - w / (q : ℂ)‖ := by linarith

/-- For a natural base `N ≠ 1` and real part at least one, the reciprocal Euler factor
`(1 - N ^ (-s))⁻¹` differs from `1` by at most `2 * N ^ (-Re s)`. The base `N = 0` is allowed:
then `0 ^ (-s) = 0` and both sides vanish. -/
theorem norm_inv_one_sub_natCast_cpow_neg_sub_one_le {N : ℕ} (hN : N ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : ‖(1 - (N : ℂ) ^ (-s))⁻¹ - 1‖ ≤ 2 * (N : ℝ) ^ (-s.re) := by
  have hnorm : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) :=
    norm_natCast_cpow_of_re_ne_zero N (by rw [neg_re]; linarith)
  rw [← hnorm]
  refine TauCeti.norm_inv_one_sub_sub_one_le ?_
  rw [hnorm]
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
    norm_num
  exact Real.rpow_neg_le_half (by norm_cast; omega) hs

/-- A finite product, over nonzero natural bases in `S`, of linear Euler factors
`1 - c p * p ^ e(z)` is differentiable at `s` when the exponent `e` is differentiable there. -/
theorem differentiableAt_prod_one_sub_mul_cpow (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0)
    (c : ℕ → ℂ) {e : ℂ → ℂ} {s : ℂ} (he : DifferentiableAt ℂ e s) :
    DifferentiableAt ℂ (fun z ↦ ∏ p ∈ S, (1 - c p * (p : ℂ) ^ e z)) s :=
  DifferentiableAt.fun_finsetProd fun p hp ↦ by
    have : NeZero (p : ℂ) := ⟨Nat.cast_ne_zero.mpr (hS p hp)⟩
    fun_prop

/-- A finite product, over nonzero natural bases in `S`, of quadratic Euler factors
`1 - a p * p ^ e₁(z) + c p * p ^ e₂(z)` is differentiable at `s`
when the exponents `e₁`, `e₂` are differentiable there. -/
theorem differentiableAt_prod_one_sub_mul_cpow_add_mul_cpow (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≠ 0) (a c : ℕ → ℂ) {e₁ e₂ : ℂ → ℂ} {s : ℂ}
    (he₁ : DifferentiableAt ℂ e₁ s) (he₂ : DifferentiableAt ℂ e₂ s) :
    DifferentiableAt ℂ (fun z ↦ ∏ p ∈ S,
      (1 - a p * (p : ℂ) ^ e₁ z + c p * (p : ℂ) ^ e₂ z)) s :=
  DifferentiableAt.fun_finsetProd fun p hp ↦ by
    have : NeZero (p : ℂ) := ⟨Nat.cast_ne_zero.mpr (hS p hp)⟩
    fun_prop

end Complex
