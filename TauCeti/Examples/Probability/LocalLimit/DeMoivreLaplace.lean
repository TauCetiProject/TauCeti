/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.DeMoivreLaplace
public import TauCeti.Probability.RandomWalk.Endpoints
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Examples for the local de Moivre–Laplace theorem

`TauCeti.Probability.binomial_localLimit_ratio` says that for `0 < p < 1` the ratio of
`P(Bin(n, p) = k)` to the normal density `g_n` with mean `n p` and variance `n p (1 - p)` at `k`
tends to `1`, uniformly over the window `|k - n p| ≤ A √n`. The examples below show that both
restrictions are needed, and read the fair-coin case as a statement about the simple random walk.

* *The parameter must be nondegenerate.* For `p = 0` or `p = 1` the variance is `0`, the normal
  density is the zero function, and the quotient is `0` by Lean's convention `x / 0 = 0`: the
  error is `1` at every `k` and every `n`, and the conclusion fails for every window `A ≥ 0`.
* *The window is needed.* At the extreme point `k = n` the probability is `pⁿ`, and the ratio is
  `√(2π p (1 - p) n) · rⁿ` with `r = p exp ((1 - p) / (2 p))`. For `0 < p < 1` it tends to `0`
  when `r < 1`, which is the case for a fair coin, where `r = e^(1/2) / 2`, and to `∞` when
  `r ≥ 1`; in no case does it tend to `1`, so the ratio is not uniformly close to `1` over all `k`.
* *The simple random walk.* The position `S_{2n}` of the simple random walk at time `2n` is
  `2 Bin(2n, 1/2) - 2n`, so if `2 kₙ / √(2n) → x` then
  `√(π n) · P(S_{2n} = 2 kₙ) → exp (-x² / 2)`, and in particular `√(π n) · P(S_{2n} = 0) → 1`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.1.2 (p. 114).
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
    mul_pow, div_eq_mul_inv, mul_inv, inv_inv, inv_inv,
    show 2 * π * (n * p * (1 - p)) = 2 * π * p * (1 - p) * n by ring]
  ring

/-- If `0 ≤ r < 1`, then `√(c n) · rⁿ → 0`. -/
private theorem tendsto_sqrt_mul_mul_pow_of_lt_one {c r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Tendsto (fun n : ℕ ↦ √(c * n) * r ^ n) atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).const_mul √|c|
  rw [mul_zero] at h
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h
  -- `√(c n) ≤ √|c| √n ≤ √|c| n`.
  calc √(c * n) * r ^ n ≤ √(|c| * n) * r ^ n := by gcongr; exact le_abs_self c
    _ = √|c| * (√n * r ^ n) := by rw [Real.sqrt_mul (abs_nonneg c), mul_assoc]
    _ ≤ √|c| * (n * r ^ n) := by
      gcongr
      exact Real.sqrt_le_self_iff.2 <|
        (Nat.eq_zero_or_pos n).imp (by simp [·]) (by exact_mod_cast ·)

/-- For a fair coin, the ratio of `P(Bin(n, 1/2) = n) = 2⁻ⁿ` to the normal density with mean `n / 2`
and variance `n / 4` at `n` tends to `0`: it is `√(π n / 2) · (e^(1/2) / 2)ⁿ`, and `e^(1/2) < 2`. -/
theorem tendsto_binomial_real_self_div_gaussianPDFReal_half :
    Tendsto (fun n : ℕ ↦ Bin(n, half).real {n} /
      gaussianPDFReal (n * half) (n * half * (1 - half) : ℝ).toNNReal n) atTop (𝓝 0) := by
  simp_rw [binomial_real_self_div_gaussianPDFReal]
  refine tendsto_sqrt_mul_mul_pow_of_lt_one (mul_nonneg (nonneg _) (exp_pos _).le) ?_
  -- `e^(1/2) < 2`, since `(e^(1/2))² = e < 4`.
  have h : exp (1 / 2) * exp (1 / 2) < 2 * 2 := by
    rw [← Real.exp_add]
    norm_num
    linarith [Real.exp_one_lt_three]
  have h' : exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  norm_num [coe_half]
  linarith

/-- For every `p`, the ratio of `P(Bin(n, p) = n)` to the normal density with mean `n p` and
variance `n p (1 - p)` at `n` does not tend to `1`. Writing it as `√(2π p (1 - p) n) · rⁿ`, it is
identically `0` when `p = 0` or `p = 1`, and otherwise tends to `0` if `r < 1` and to `∞` if
`r ≥ 1`. -/
theorem not_tendsto_binomial_real_self_div_gaussianPDFReal_nhds_one (p : I) :
    ¬ Tendsto (fun n : ℕ ↦ Bin(n, p).real {n} /
      gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal n) atTop (𝓝 1) := by
  simp_rw [binomial_real_self_div_gaussianPDFReal]
  set c := 2 * π * p * (1 - p)
  set r := (p : ℝ) * exp ((1 - p) / (2 * p))
  intro h
  rcases lt_or_ge r 1 with hr | hr
  · exact zero_ne_one <| tendsto_nhds_unique
      (tendsto_sqrt_mul_mul_pow_of_lt_one (mul_nonneg (nonneg p) (exp_pos _).le) hr) h
  -- For `c = 0` the sequence vanishes; for `c > 0` it is at least `√(c n) → ∞`.
  have hc : 0 < c := by
    refine lt_of_le_of_ne (mul_nonneg (mul_nonneg (by positivity) (nonneg p))
      (sub_nonneg.2 (le_one p))) fun hc ↦ ?_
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

/-! ### The simple random walk -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- **The local limit theorem for the simple random walk.** If `2 kₙ / √(2n) → x`, then
`√(π n) · P(S_{2n} = 2 kₙ) → exp (-x² / 2)`, that is,
`P(S_{2n} = 2 kₙ) ∼ (π n)^(-1/2) exp (-x² / 2)`. -/
theorem tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq (h : IsSimpleRandomWalk P ξ)
    {k : ℕ → ℤ} {x : ℝ} (hk : Tendsto (fun n : ℕ ↦ 2 * k n / √(2 * n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ √(π * n) * P.real {ω | partialSum ξ (2 * n) ω = 2 * k n})
      atTop (𝓝 (exp (-x ^ 2 / 2))) := by
  -- `S_{2n} = 2 kₙ` exactly when the walk makes `n + kₙ` up-steps out of `2n`.
  have heq (n : ℕ) : P.real {ω | partialSum ξ (2 * n) ω = 2 * k n} =
      Bin(ℤ, 2 * n, half).real {(n : ℤ) + k n} := by
    rw [← h.measureReal_partialSum_eq_two_mul_sub]
    congr 3 with ω
    push_cast
    ring_nf
  simp_rw [heq]
  exact tendsto_sqrt_mul_map_cast_binomial_two_mul hk

/-- The return probability of the simple random walk satisfies
`√(π n) · P(S_{2n} = 0) → 1`. -/
theorem tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq_zero (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ √(π * n) * P.real {ω | partialSum ξ (2 * n) ω = 0}) atTop (𝓝 1) := by
  simpa using tendsto_sqrt_mul_measureReal_partialSum_two_mul_eq h (k := 0) (x := 0)
    (by simp)

end TauCeti.Examples.DeMoivreLaplace
