/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.DeMoivreLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Binomial probabilities against the normal density

Examples for the local de Moivre–Laplace theorem `TauCeti.Probability.binomial_localLimit_ratio`
and its fair-coin form `TauCeti.Probability.tendsto_sqrt_mul_map_cast_binomial_two_mul`.

* Inside the window `|k - n p| ≤ A √n` the ratio of `P(Bin(n, p) = k)` to the normal density `g`
  with mean `n p` and variance `n p (1 - p)` tends to `1`, here for `p = 3/10` and `A = 3`.
* The window cannot be dropped. At the edge `k = n` of the range, `P(Bin(n, p) = n) = pⁿ` and,
  for `0 < p < 1`, `pⁿ / g(n) = √(2π n p (1 - p)) · (p exp ((1 - p) / (2p)))ⁿ`, which tends to
  `0` when `1/2 ≤ p < 1`, because then `p exp ((1 - p) / (2p)) < 1`. For `p = 1` the variance is
  `0`, so `g` is the zero function and the ratio is `0`. Symmetrically, the ratio at `k = 0`
  tends to `0` when `p ≤ 1/2`, the case `p = 0` again by a zero density. So for every `p` the
  ratio does not tend to `1` uniformly over `0 ≤ k ≤ n`
  (`TauCeti.Examples.DeMoivreLaplace.tendsto_binomial_real_self_div_gaussianPDFReal` and
  `TauCeti.Examples.DeMoivreLaplace.tendsto_binomial_real_zero_div_gaussianPDFReal`).
* The hypothesis `0 < p` cannot be dropped: for `p = 0` the variance is `0`, the normal density
  is the zero function and the error at `k = 0` is `1` for every `n`.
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
open scoped NNReal Topology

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

/-! ## The window is needed -/

/-- For `1/2 ≤ a ≤ 1`, the ratio of `aⁿ` to the normal density with variance `n a (1 - a)` at a
point at distance `n (1 - a)` from its mean tends to `0`: for `a < 1` it equals
`√(2π a (1 - a)) · √n · exp (-c n)` with `c = -(log a + (1 - a) / (2a)) > 0`, and for `a = 1` the
density is the zero function. -/
private theorem tendsto_pow_div_gaussianPDFReal {a : ℝ} (ha : 1 / 2 ≤ a) (ha₁ : a ≤ 1)
    {μ y : ℕ → ℝ} (hy : ∀ n, (y n - μ n) ^ 2 = (n * (1 - a)) ^ 2) :
    Tendsto (fun n : ℕ ↦ a ^ n / gaussianPDFReal (μ n) (n * a * (1 - a)).toNNReal (y n))
      atTop (𝓝 0) := by
  rcases ha₁.eq_or_lt with rfl | ha₁
  · simp
  have ha₀ : 0 < a := by linarith
  set c := -(log a + (1 - a) / (2 * a))
  -- `log a < a - 1` and `(1 - a) / (2a) ≤ 1 - a`, since `2a ≥ 1`.
  have hc : 0 < c := by
    have h₁ := log_lt_sub_one_of_pos ha₀ ha₁.ne
    have h₂ : (1 - a) / (2 * a) ≤ 1 - a := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).comp
    tendsto_natCast_atTop_atTop).const_mul √(2 * π * (a * (1 - a)))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hE : -(n * (1 - a)) ^ 2 / (2 * (n * a * (1 - a))) = -(n * ((1 - a) / (2 * a))) := by
    field_simp
  have hsqrt : √(2 * π * (n * a * (1 - a))) = √(2 * π * (a * (1 - a))) * √n := by
    rw [← sqrt_mul (by positivity)]
    ring_nf
  have hexp : exp (-c * n) = a ^ n * exp (n * ((1 - a) / (2 * a))) := by
    rw [← exp_log ha₀, ← exp_natCast_mul, ← exp_add, exp_log ha₀]
    congr 1
    ring
  simp only [Function.comp_apply, gaussianPDFReal_def,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (n : ℝ) * a * (1 - a)), hy, hE, hsqrt, exp_neg,
    ← sqrt_eq_rpow, hexp]
  field_simp

/-- For `1/2 ≤ p`, the ratio of `P(Bin(n, p) = n) = pⁿ` to the normal density with mean `n p`
and variance `n p (1 - p)` at `n` tends to `0`. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal {p : I} (hp : 1 / 2 ≤ (p : ℝ)) :
    Tendsto (fun n : ℕ ↦ Bin(n, p).real {n} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n) atTop (𝓝 0) := by
  simp only [binomial_real_self]
  exact tendsto_pow_div_gaussianPDFReal hp p.property.2 fun n ↦ by ring

/-- For `p ≤ 1/2`, the ratio of `P(Bin(n, p) = 0) = (1 - p)ⁿ` to the normal density with mean
`n p` and variance `n p (1 - p)` at `0` tends to `0`. -/
theorem tendsto_binomial_real_zero_div_gaussianPDFReal {p : I} (hp : (p : ℝ) ≤ 1 / 2) :
    Tendsto (fun n : ℕ ↦ Bin(n, p).real {0} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal 0) atTop (𝓝 0) := by
  simp only [binomial_real_zero]
  convert tendsto_pow_div_gaussianPDFReal (a := 1 - p) (by linarith) (by linarith [p.property.1])
    (μ := fun n ↦ n * p) (y := fun _ ↦ 0) (fun n ↦ by ring) using 5 with n
  ring_nf

/-- **The window is needed.** For every `p`, the ratio of `P(Bin(n, p) = k)` to the normal
density with mean `n p` and variance `n p (1 - p)` at `k` does not tend to `1` uniformly over
`0 ≤ k ≤ n`: it tends to `0` at `k = n` if `1/2 ≤ p`, and at `k = 0` if `p ≤ 1/2`. -/
example (p : I) : ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
    |Bin(n, p).real {k} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k - 1| ≤ ε := by
  intro h
  rcases le_total (1 / 2) (p : ℝ) with hp | hp
  · obtain ⟨n, hn, hlt⟩ := ((h (1 / 2) (by norm_num)).and
      ((tendsto_binomial_real_self_div_gaussianPDFReal hp).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have := (abs_le.1 (hn n le_rfl)).1
    linarith
  · obtain ⟨n, hn, hlt⟩ := ((h (1 / 2) (by norm_num)).and
      ((tendsto_binomial_real_zero_div_gaussianPDFReal hp).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have := (abs_le.1 (hn 0 (Nat.zero_le n))).1
    push_cast at this
    linarith

/-! ## The hypothesis `0 < p` is needed -/

/-- For `p = 0` and `A ≥ 0` the conclusion of the local de Moivre–Laplace theorem fails: at
`k = 0` the probability is `1`, the normal density is the zero function, and the ratio is
`1 / 0 = 0`. -/
example {A : ℝ} (hA : 0 ≤ A) : ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    |(k : ℝ) - n * (0 : I)| ≤ A * √(n : ℝ) →
      |Bin(n, 0).real {k} / gaussianPDFReal (n * (0 : I)) (n * (0 : I) * (1 - (0 : I)) : ℝ).toNNReal
        k - 1| ≤ ε := by
  intro h
  obtain ⟨n, hn⟩ := (h (1 / 2) (by norm_num)).exists
  have h₀ : |((0 : ℕ) : ℝ) - n * (0 : I)| ≤ A * √(n : ℝ) := by
    simp only [Set.Icc.coe_zero, mul_zero, CharP.cast_eq_zero, sub_zero, abs_zero]
    positivity
  have := hn 0 h₀
  norm_num [Set.Icc.coe_zero] at this

/-! ## The simple random walk -/

/-- For every fixed integer `j`, `√(π n) · P(Bin(2n, 1/2) = n + j) → 1`: the simple random walk
sits at `2j` at time `2n` with probability equivalent to `(π n)^(-1/2)`. -/
example (j : ℤ) : Tendsto (fun n : ℕ ↦ √(π * n) *
    Bin(ℤ, 2 * n, ⟨1 / 2, by norm_num, by norm_num⟩).real {(n : ℤ) + j}) atTop (𝓝 1) := by
  have hk : Tendsto (fun n : ℕ ↦ 2 * ((fun _ : ℕ ↦ j) n : ℝ) / √(2 * n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  simpa using tendsto_sqrt_mul_map_cast_binomial_two_mul hk

/-- With `kₙ` the integer nearest to `√(2n) / 2`, so that `2kₙ / √(2n) → 1`,
`√(π n) · P(Bin(2n, 1/2) = n + kₙ) → exp (-1/2)`. -/
example : Tendsto (fun n : ℕ ↦ √(π * n) * Bin(ℤ, 2 * n, ⟨1 / 2, by norm_num, by norm_num⟩).real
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
