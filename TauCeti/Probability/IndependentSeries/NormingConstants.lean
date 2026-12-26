/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecificLimits.Kronecker
import TauCeti.Probability.IndependentSeries.TwoSeries

/-!
# Kolmogorov's strong law with norming constants

Let `X i` be independent square-integrable real random variables and let `b` be a monotone real
sequence tending to infinity. If `∑ Var(X i) / (b i)² < ∞`, then the normalized centred sums
`(∑_{i<n} (X i - E X i)) / b n` tend to `0` almost surely. For `b n = n` and identically
distributed square-integrable `X i` this is a strong law of large numbers; slower norming
sequences such as `b n = √n (log n)^(1/2 + δ)` give rates of convergence in the strong law.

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

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Exercise 2.5.4 and the proof of
  Theorem 2.5.11.
* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Lemma 8.16
  (Kronecker) and Proposition 8.17 (the case `b n = n`; independence is needed but not stated
  there).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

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

end TauCeti.Probability
