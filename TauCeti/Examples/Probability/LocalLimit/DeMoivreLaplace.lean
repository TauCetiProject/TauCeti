/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.DeMoivreLaplace
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Examples for the local de Moivre–Laplace theorem

`TauCeti.Probability.binomial_localLimit_ratio` says that for `0 < p < 1` the ratio of
`P(Bin(n, p) = k)` to the normal density `g_n` with mean `n p` and variance `n p (1 - p)` at `k`
tends to `1`, uniformly over the window `|k - n p| ≤ A √n`. The examples below show that both
restrictions are needed.

* *The parameter must be nondegenerate.* For `p = 0` or `p = 1` the variance is `0`, the normal
  density is the zero function, and the quotient is `0` by Lean's convention `x / 0 = 0`: the
  error is `1` at every `k` and every `n`, and the conclusion fails for every window `A ≥ 0`.
* *The window is needed.* At the extreme point `k = n` the probability is `pⁿ`, and the ratio is
  `√(2π p (1 - p) n) · rⁿ` with `r = p exp ((1 - p) / (2 p))`. For `0 < p < 1` it tends to `0`
  when `r < 1`, which is the case for a fair coin, where `r = e^(1/2) / 2`, and to `∞` when
  `r ≥ 1`; in no case does it tend to `1`, so the ratio is not uniformly close to `1` over all `k`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real unitInterval TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.DeMoivreLaplace

/-! ### Degenerate parameters -/

/-- For `p = 0` or `p = 1` the normal density with variance `n p (1 - p) = 0` is the zero
function, so the quotient `P(Bin(n, p) = k) / g_n(k)` is `0` and its distance to `1` is `1`, at
every `k` and every `n`. -/
theorem abs_binomial_real_singleton_div_gaussianPDFReal_sub_one_eq_one {p : I}
    (hp : (p : ℝ) = 0 ∨ (p : ℝ) = 1) (n k : ℕ) :
    |Bin(n, p).real {k} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k - 1| = 1 := by
  have hv : ((n : ℝ) * p * (1 - p)).toNNReal = 0 := by
    rcases hp with hp | hp <;> simp [hp]
  simp [hv, gaussianPDFReal_zero_var]

/-- For `p = 0` or `p = 1` the conclusion of the local de Moivre–Laplace theorem fails on every
window `|k - n p| ≤ A √n` with `A ≥ 0`: the window contains the atom `k = n p` of `Bin(n, p)`,
where the error is `1`. -/
theorem not_binomial_localLimit_ratio_of_eq_zero_or_eq_one {p : I}
    (hp : (p : ℝ) = 0 ∨ (p : ℝ) = 1) {A : ℝ} (hA : 0 ≤ A) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) - n * p| ≤ A * √(n : ℝ) →
      |Bin(n, p).real {k} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k - 1| ≤
        ε := by
  intro h
  obtain ⟨n, hn⟩ := (h (1 / 2) (by norm_num)).exists
  -- The atom `k = n p` lies in the window.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) = n * p := by
    rcases hp with hp | hp
    · exact ⟨0, by simp [hp]⟩
    · exact ⟨n, by simp [hp]⟩
  have := hn k (by rw [hk, sub_self, abs_zero]; positivity)
  rw [abs_binomial_real_singleton_div_gaussianPDFReal_sub_one_eq_one hp] at this
  norm_num at this

/-! ### The window is needed -/

/-- At the extreme point `k = n`, the ratio of `P(Bin(n, p) = n) = pⁿ` to the normal density with
mean `n p` and variance `n p (1 - p)` is `√(2π p (1 - p) n) · (p exp ((1 - p) / (2 p)))ⁿ`. This
holds for every `p` and `n`, both sides being `0` when `n = 0`, `p = 0` or `p = 1`. -/
theorem binomial_real_self_div_gaussianPDFReal (p : I) (n : ℕ) :
    Bin(n, p).real {n} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n =
      √(2 * π * p * (1 - p) * n) * (p * exp ((1 - p) / (2 * p))) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gaussianPDFReal_zero_var]
  rcases eq_or_lt_of_le (nonneg p) with hp₀ | hp₀
  · simp [← hp₀, hn]
  rcases eq_or_lt_of_le (le_one p) with hp₁ | hp₁
  · simp [hp₁, gaussianPDFReal_zero_var]
  have hv : (((n : ℝ) * p * (1 - p)).toNNReal : ℝ) = n * p * (1 - p) :=
    Real.coe_toNNReal _ (by positivity)
  -- The exponent of the normal density at `n` is `-(n (1 - p)) ² / (2 n p (1 - p))`.
  have hexp : -((n : ℝ) - n * p) ^ 2 / (2 * (n * p * (1 - p))) = -(n * ((1 - p) / (2 * p))) := by
    field_simp [(sub_pos.2 hp₁).ne']
  rw [binomial_real_self, gaussianPDFReal_def, hv]
  beta_reduce
  rw [hexp, Real.exp_neg, Real.exp_natCast_mul,
    show 2 * π * (n * p * (1 - p)) = 2 * π * p * (1 - p) * n by ring]
  field_simp
  ring

/-- At the extreme point `k = n`, the ratio of `P(Bin(n, p) = n) = pⁿ` to the normal density with
mean `n p` and variance `n p (1 - p)` tends to `0` whenever `r = p exp ((1 - p) / (2 p)) < 1`: it
is `√(2π p (1 - p) n) · rⁿ`. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal_of_lt_one {p : I}
    (hr : (p : ℝ) * exp ((1 - p) / (2 * p)) < 1) :
    Tendsto (fun n : ℕ ↦ Bin(n, p).real {n} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n) atTop (𝓝 0) := by
  simp_rw [binomial_real_self_div_gaussianPDFReal]
  have hc : (0 : ℝ) ≤ 2 * π * p * (1 - p) :=
    mul_nonneg (mul_nonneg (by positivity) (nonneg p)) (one_sub_nonneg p)
  simp_rw [Real.sqrt_mul hc, mul_assoc √_]
  simpa only [mul_zero] using
    (tendsto_sqrt_mul_pow_of_lt_one (mul_nonneg (nonneg p) (exp_pos _).le) hr).const_mul
      √(2 * π * p * (1 - p))

/-- For a fair coin, the ratio of `P(Bin(n, 1/2) = n) = 2⁻ⁿ` to the normal density with mean `n / 2`
and variance `n / 4` at `n` tends to `0`: it is `√(π n / 2) · (e^(1/2) / 2)ⁿ`, and `e^(1/2) < 2`. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal_half :
    Tendsto (fun n : ℕ ↦ Bin(n, half).real {n} /
      gaussianPDFReal (n * half) (n * half * (1 - half) : ℝ).toNNReal n) atTop (𝓝 0) := by
  refine tendsto_binomial_real_self_div_gaussianPDFReal_of_lt_one ?_
  -- The geometric ratio is `e^(1/2) / 2 < 1`, since `(e^(1/2))² = e < 4`.
  have hr : (half : ℝ) * exp ((1 - half) / (2 * half)) = exp (1 / 2) / 2 := by
    rw [coe_half, show (1 - 1 / 2 : ℝ) / (2 * (1 / 2)) = 1 / 2 by norm_num]
    ring
  have hsq : exp (1 / 2) * exp (1 / 2) = exp 1 := by
    rw [← Real.exp_add, add_halves]
  rw [hr]
  nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_three]

/-- For every `p`, the ratio of `P(Bin(n, p) = n)` to the normal density with mean `n p` and
variance `n p (1 - p)` at `n` does not tend to `1`. Writing it as `√(2π p (1 - p) n) · rⁿ`, it is
identically `0` when `p = 0` or `p = 1`, and otherwise tends to `0` if `r < 1` and to `∞` if
`r ≥ 1`. -/
theorem not_tendsto_binomial_real_self_div_gaussianPDFReal_nhds_one (p : I) :
    ¬ Tendsto (fun n : ℕ ↦ Bin(n, p).real {n} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n) atTop (𝓝 1) := by
  intro h
  rcases lt_or_ge ((p : ℝ) * exp ((1 - p) / (2 * p))) 1 with hr | hr
  · exact zero_ne_one
      (tendsto_nhds_unique (tendsto_binomial_real_self_div_gaussianPDFReal_of_lt_one hr) h)
  simp_rw [binomial_real_self_div_gaussianPDFReal] at h
  set c := 2 * π * p * (1 - p)
  have hc₀ : 0 ≤ c := mul_nonneg (mul_nonneg (by positivity) (nonneg p)) (one_sub_nonneg p)
  -- For `c = 0` the sequence vanishes; for `c > 0` it is at least `√(c n) → ∞`.
  have hc : 0 < c := by
    refine lt_of_le_of_ne hc₀ fun hc ↦ ?_
    simp only [← hc, zero_mul, Real.sqrt_zero] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  have hsqrt : Tendsto (fun n : ℕ ↦ √(c * n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n ↦ ?_) hsqrt) 1 h
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hr)

/-- For every `p`, the ratio of `P(Bin(n, p) = k)` to the normal density with mean `n p` and
variance `n p (1 - p)` at `k` is not uniformly close to `1` over all `k ≤ n`: the restriction of
the local de Moivre–Laplace theorem to a window `|k - n p| ≤ A √n` cannot be dropped. -/
theorem not_forall_abs_binomial_real_singleton_div_gaussianPDFReal_sub_one_le (p : I) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |Bin(n, p).real {k} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k - 1| ≤
        ε := by
  refine fun h ↦ not_tendsto_binomial_real_self_div_gaussianPDFReal_nhds_one p <|
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq]
  exact (hn n le_rfl).trans_lt (half_lt_self hε)

end TauCeti.Examples.DeMoivreLaplace
