/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.PSeries.LogPower
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecificLimits.Kronecker
import TauCeti.Probability.IndependentSeries.TwoSeries

/-!
# Kolmogorov's strong law with norming constants

Let `X i` be independent square-integrable real random variables and let `b` be a monotone real
sequence tending to infinity. If `∑ Var(X i) / (b i)² < ∞`, then the normalized centred sums
`(∑_{i<n} (X i - E X i)) / b n` tend to `0` almost surely. For `b n = n` and identically
distributed square-integrable `X i` this is a strong law of large numbers; slower norming
sequences such as `b n = √n (log n)^(1/2 + δ)` give rates of convergence in the strong law.

For that sequence, written `b n = √n (log n)^s` with `s > 1/2`, the hypothesis holds as soon as
the variances are bounded: then `Var(X i) / (b i)² ≤ C / (i (log i)^(2s))`, a convergent Bertrand
series (`Real.summable_inv_natCast_mul_log_rpow_iff`). So the centred sums of independent variables
with bounded variances are `o(√n (log n)^s)` almost surely. For bounded variances the exponent
cannot be lowered to `s = 1/2`: independent `X i` equal to `±√(i log i)` with probability
`1 / (2 i log i)` each (for `i ≥ 3`) and to `0` otherwise have mean `0` and variance `1`, but by the
second Borel–Cantelli lemma `|X i| = √(i log i)` infinitely often, so their sums are not
`o(√(n log n))`. For identically distributed variables the law of the iterated logarithm gives the
sharper rate `O(√(n log log n))`.

The proof applies the centred two-series theorem
(`TauCeti.Probability.ae_exists_tendsto_partialSum_sub_integral_of_summable_variance`) to the
rescaled variables `X i / b i` and then Kronecker's lemma
(`TauCeti.tendsto_sum_div_of_tendsto_sum_div`) pathwise. No positivity of `b` is needed: at the
finitely many indices where `b i = 0`, both the rescaled variable and the summand
`Var(X i) / (b i)²` are `0`.

## Main results

* `TauCeti.Probability.ae_tendsto_sum_sub_integral_div`: for independent square-integrable `X i`
  and a monotone `b` tending to infinity with `∑ Var(X i) / (b i)² < ∞`, almost surely
  `(∑_{i<n} (X i - E X i)) / b n → 0`.
* `TauCeti.Probability.ae_tendsto_sum_sub_integral_div_sqrt_mul_log_rpow`: for independent
  square-integrable `X i` with bounded variances and `s > 1/2`, almost surely
  `(∑_{i<n} (X i - E X i)) / (√n (log n)^s) → 0`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Exercise 2.5.4, and Theorem 2.5.11
  for identically distributed variables.
* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Lemma 8.16
  (Kronecker) and Proposition 8.17 (the case `b n = n`; independence is needed but not stated
  there).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology Real

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Kolmogorov's strong law with norming constants.** Let `X i` be independent
square-integrable real random variables and let `b` be monotone with `b n → ∞`. If
`∑ Var(X i) / (b i)² < ∞`, then `(∑_{i<n} (X i - E X i)) / b n → 0` almost surely. -/
theorem ae_tendsto_sum_sub_integral_div (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) {b : ℕ → ℝ} (hb : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hvar : Summable fun i ↦ variance (X i) μ / b i ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ i ∈ range n, (X i ω - μ[X i])) / b n) atTop (𝓝 0) := by
  -- The rescaled variables `X i / b i`, written as `(b i)⁻¹ * X i`, satisfy the hypotheses of the
  -- centred two-series theorem.
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (b i)⁻¹ * X i ω
  have hYind : iIndepFun Y μ := hind.comp (fun i x ↦ (b i)⁻¹ * x) fun _ ↦ measurable_const_mul _
  have hYL2 (i : ℕ) : MemLp (Y i) 2 μ := (hL2 i).const_mul _
  have hYvar : Summable fun i ↦ variance (Y i) μ :=
    hvar.congr fun i ↦ by rw [variance_const_mul, inv_pow, inv_mul_eq_div]
  filter_upwards [ae_exists_tendsto_partialSum_sub_integral_of_summable_variance Y hYind hYL2
    hYvar] with ω ⟨l, hl⟩
  -- Pathwise, the series `∑ (X i ω - E X i) / b i` converges, so Kronecker's lemma applies.
  refine tendsto_sum_div_of_tendsto_sum_div hb hb_top (s := l) (hl.congr fun n ↦ ?_)
  refine (partialSum_apply _ _ _).trans (sum_congr rfl fun i _ ↦ ?_)
  rw [integral_const_mul, ← mul_sub, inv_mul_eq_div]

/-- **A rate in the strong law for bounded variances.** Let `X i` be independent square-integrable
real random variables whose variances are bounded by a constant `C`, and let `s > 1/2`. Then
`(∑_{i<n} (X i - E X i)) / (√n (log n)^s) → 0` almost surely. For independent identically
distributed `X i` with mean `0` and finite variance this says that `(∑_{i<n} X i) / (√n (log n)^s)`
tends to `0` almost surely. -/
theorem ae_tendsto_sum_sub_integral_div_sqrt_mul_log_rpow (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hL2 : ∀ i, MemLp (X i) 2 μ) {C : ℝ} (hvar : ∀ i, variance (X i) μ ≤ C) {s : ℝ}
    (hs : 1 / 2 < s) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ i ∈ range n, (X i ω - μ[X i])) / (√(n : ℝ) * log n ^ s))
      atTop (𝓝 0) := by
  -- The norming sequence `b n = √n (log n)^s` is monotone and tends to infinity.
  have hb : Monotone fun n : ℕ ↦ √(n : ℝ) * log n ^ s := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact mul_le_mul (sqrt_le_sqrt hmn')
      (rpow_le_rpow (log_natCast_nonneg m) (log_natCast_le_log_natCast hmn) (by linarith))
      (by positivity) (by positivity)
  have hb_top : Tendsto (fun n : ℕ ↦ √(n : ℝ) * log n ^ s) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
      ((tendsto_rpow_atTop (by linarith)).comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine ae_tendsto_sum_sub_integral_div X hind hL2 hb hb_top ?_
  -- `Var(X i) / (√i (log i)^s)² ≤ C / (i (log i)^(2s))`, a convergent Bertrand series.
  have hsq (i : ℕ) : (√(i : ℝ) * log i ^ s) ^ 2 = i * log i ^ (2 * s) := by
    rw [mul_pow, sq_sqrt i.cast_nonneg, mul_comm 2 s, rpow_mul (log_natCast_nonneg i),
      rpow_two]
  have hB : Summable fun i : ℕ ↦ ((i : ℝ) * log i ^ (2 * s))⁻¹ :=
    summable_inv_natCast_mul_log_rpow_iff.2 (by linarith)
  refine (hB.mul_left C).of_nonneg_of_le
    (fun i ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) fun i ↦ ?_
  rw [hsq, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hvar i) (by positivity)

end TauCeti.Probability
