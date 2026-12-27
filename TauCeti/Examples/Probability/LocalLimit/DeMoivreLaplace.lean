/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.DeMoivreLaplace
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Binomial probabilities against the normal density

Examples for the local de Moivre–Laplace theorem `TauCeti.Probability.binomial_localLimit_ratio`
and its fair-coin form `TauCeti.Probability.tendsto_sqrt_mul_map_cast_binomial_two_mul`. The first
says that for `0 < p < 1` the ratio of `P(Bin(n, p) = k)` to the normal density `g_n` with mean
`n p` and variance `n p (1 - p)` at `k` tends to `1`, uniformly over the window
`|k - n p| ≤ A √n`. Both restrictions are needed.

* *Inside the window* the ratio tends to `1`, here for `p = 3/10` and `A = 3`.
* *The parameter must be nondegenerate.* For `p = 0` or `p = 1` the variance is `0`, the normal
  density is the zero function, and the quotient is `0` by Lean's convention `x / 0 = 0`: the
  error is `1` at every `k` and every `n`, and the conclusion fails for every window `A ≥ 0`.
* *The window is needed.* At the extreme point `k = n` the probability is `pⁿ`, and the ratio is
  `√(2π p (1 - p) n) · rⁿ` with `r = p exp ((1 - p) / (2 p))`. For `0 < p < 1` it tends to `0`
  when `r < 1`, which is the case for `1/2 ≤ p < 1`, and to `∞` when `r ≥ 1`; in no case does it
  tend to `1`, so the ratio is not uniformly close to `1` over all `k`. Symmetrically, the ratio
  at `k = 0` tends to `0` when `p ≤ 1/2`.
* For the simple random walk `S`, whose position `S_{2n}` is `2 Bin(2n, 1/2) - 2n`, the
  probability `P(S_{2n} = 2j)` is equivalent to `(π n)^(-1/2)` for every fixed `j`, and
  `P(S_{2n} = 2kₙ)` with `kₙ` the integer nearest to `√(2n) / 2` is equivalent to
  `(π n)^(-1/2) exp (-1/2)`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.1.2 (p. 114).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, third edition,
  Chapter VII, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real unitInterval TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.DeMoivreLaplace

/-! ## Inside the window -/

/-- The local de Moivre–Laplace theorem for `p = 3/10` on the window `|k - 3n/10| ≤ 3 √n`, where
the normal density has mean `3n/10` and variance `21n/100`. -/
example : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) - n * (3 / 10)| ≤ 3 * √(n : ℝ) →
    |Bin(n, ⟨3 / 10, by norm_num, by norm_num⟩).real {k} /
      gaussianPDFReal (n * (3 / 10)) (n * (21 / 100) : ℝ).toNNReal k - 1| ≤ ε := by
  intro ε hε
  filter_upwards [binomial_localLimit_ratio (p := ⟨3 / 10, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) 3 ε hε] with n hn k hk
  convert hn k hk using 6
  norm_num [mul_assoc]

/-! ## Degenerate parameters -/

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

/-! ## The window is needed -/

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

/-- For `1/2 ≤ p`, the ratio of `P(Bin(n, p) = n) = pⁿ` to the normal density with mean `n p`
and variance `n p (1 - p)` at `n` tends to `0`: for `p < 1` the geometric ratio
`p exp ((1 - p) / (2 p))` is less than `1`, and for `p = 1` the density is the zero function. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal {p : I} (hp : 1 / 2 ≤ (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ Bin(n, p).real {n} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le (le_one p) with hp₁ | hp₁
  · simp [hp₁, gaussianPDFReal_zero_var]
  have hp₀ : 0 < (p : ℝ) := by linarith
  refine tendsto_binomial_real_self_div_gaussianPDFReal_of_lt_one ?_
  -- `log p < p - 1` and `(1 - p) / (2 p) ≤ 1 - p`, since `2 p ≥ 1`.
  have h₁ := log_lt_sub_one_of_pos hp₀ hp₁.ne
  have h₂ : (1 - p : ℝ) / (2 * p) ≤ 1 - p := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc (p : ℝ) * exp ((1 - p) / (2 * p)) = exp (log p + (1 - p) / (2 * p)) := by
        rw [Real.exp_add, exp_log hp₀]
    _ < 1 := exp_lt_one_iff.2 (by linarith)

/-- For `p ≤ 1/2`, the ratio of `P(Bin(n, p) = 0) = (1 - p)ⁿ` to the normal density with mean
`n p` and variance `n p (1 - p)` at `0` tends to `0`: it is the ratio at `n` for the parameter
`1 - p`. -/
theorem tendsto_binomial_real_zero_div_gaussianPDFReal {p : I} (hp : (p : ℝ) ≤ 1 / 2) :
    Tendsto (fun n : ℕ ↦ Bin(n, p).real {0} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal 0) atTop (𝓝 0) := by
  refine (tendsto_binomial_real_self_div_gaussianPDFReal (p := σ p)
    (by rw [coe_symm_eq]; linarith)).congr fun n ↦ ?_
  rw [binomial_real_self, binomial_real_zero, coe_symm_eq,
    show (n : ℝ) * (1 - p) * (1 - (1 - p)) = n * p * (1 - p) by ring]
  simp only [gaussianPDFReal_def]
  congr 4
  ring

/-- For a fair coin, the ratio of `P(Bin(n, 1/2) = n) = 2⁻ⁿ` to the normal density with mean `n / 2`
and variance `n / 4` at `n` tends to `0`: it is `√(π n / 2) · (e^(1/2) / 2)ⁿ`, and `e^(1/2) < 2`. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal_half :
    Tendsto (fun n : ℕ ↦ Bin(n, half).real {n} /
      gaussianPDFReal (n * half) (n * half * (1 - half) : ℝ).toNNReal n) atTop (𝓝 0) :=
  tendsto_binomial_real_self_div_gaussianPDFReal coe_half.ge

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

/-! ## The simple random walk -/

/-- For every fixed integer `j`, `√(π n) · P(Bin(2n, 1/2) = n + j) → 1`: the simple random walk
sits at `2j` at time `2n` with probability equivalent to `(π n)^(-1/2)`. -/
example (j : ℤ) : Tendsto (fun n : ℕ ↦ √(π * n) *
    Bin(ℤ, 2 * n, half).real {(n : ℤ) + j}) atTop (𝓝 1) := by
  have hk : Tendsto (fun n : ℕ ↦ 2 * ((fun _ : ℕ ↦ j) n : ℝ) / √(2 * n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  simpa using tendsto_sqrt_mul_map_cast_binomial_two_mul hk

/-- With `kₙ` the integer nearest to `√(2n) / 2`, so that `2kₙ / √(2n) → 1`,
`√(π n) · P(Bin(2n, 1/2) = n + kₙ) → exp (-1/2)`. -/
example : Tendsto (fun n : ℕ ↦ √(π * n) * Bin(ℤ, 2 * n, half).real
    {(n : ℤ) + round (√(2 * n : ℝ) / 2)}) atTop (𝓝 (exp (-1 / 2))) := by
  have hs : Tendsto (fun n : ℕ ↦ √(2 * n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  -- `|2 round(s/2) / s - 1| = 2 |round(s/2) - s/2| / s ≤ 1 / s` with `s = √(2n)`.
  have hk : Tendsto (fun n : ℕ ↦ 2 * (round (√(2 * n : ℝ) / 2) : ℝ) / √(2 * n : ℝ)) atTop
      (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      ?_ hs.inv_tendsto_atTop)
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [Pi.inv_apply]
    set s := √(2 * n : ℝ)
    have hpos : 0 < s := sqrt_pos.2 (by positivity)
    have hr := abs_sub_round (s / 2)
    rw [abs_sub_comm] at hr
    have heq : 2 * (round (s / 2) : ℝ) / s - 1 = 2 * ((round (s / 2) : ℝ) - s / 2) / s := by
      field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_mul, abs_two, abs_of_pos hpos, div_le_iff₀ hpos,
      inv_mul_cancel₀ hpos.ne']
    linarith
  convert tendsto_sqrt_mul_map_cast_binomial_two_mul hk using 3
  norm_num

end TauCeti.Examples.DeMoivreLaplace
