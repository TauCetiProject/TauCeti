/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.TruncationResidual
import TauCeti.Analysis.SpecialFunctions.Log.LogLog

/-!
# The unbounded parts in the Hartman–Wintner law

Let `X k` be identically distributed real random variables with `E[X 0 ^ 2] < ∞`, fix `η > 0`,
and truncate `X k` at the level `η * √(k / log (log k))` with
`TauCeti.Probability.centeredTruncation`. The truncated variables are bounded by
`2 * η * √(k / log (log k))`, which is the setting of Kolmogorov's exponential bounds. This
file shows that the residuals `X k - E[X k] - centeredTruncation (X k) P (η * √(k / log (log k)))`
do not affect the law of the iterated logarithm: almost surely their partial sums are
`o(√(n * log (log n)))`.

The proof applies `TauCeti.Probability.ae_tendsto_inv_smul_sum_sub_integral_sub_centeredTruncation`
with the scale `d k = √(k * log (log k))`. Its hypothesis, that `(d (k + 1))⁻¹` is at most a
multiple of the increment of the levels, is the discrete form of the identity
`d/dx (η * √(x / log (log x))) ~ η / (2 * √(x * log (log x)))`; it is
`TauCeti.eventually_inv_sqrt_mul_log_log_le`.

## Main result

* `TauCeti.Probability.ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log`.

## References

* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The unbounded parts in the Hartman–Wintner law are negligible.** Let `X k` be identically
distributed with `E[X 0 ^ 2] < ∞` and let `η > 0`. Truncating `X k` at the level
`η * √(k / log (log k))`, almost surely the partial sums of the residuals
`X k - E[X k] - centeredTruncation (X k) P (η * √(k / log (log k)))` are
`o(√(n * log (log n)))`. No independence is assumed. -/
theorem ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log
    {X : ℕ → Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (X k ω - ∫ y, X k y ∂P -
      centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω)) /
        √(n * log (log n))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_inv_sqrt_mul_log_log_le
  have h := ae_tendsto_inv_smul_sum_sub_integral_sub_centeredTruncation hident hX
    (r := fun k : ℕ ↦ (η * √(k / log (log k))).toNNReal) monotone_sqrt_mul_log_log
    tendsto_sqrt_mul_log_log (A := 4 / η) (N := N) (by positivity)
    fun k hk ↦ by
      rw [coe_toNNReal _ (by positivity), coe_toNNReal _ (by positivity), ← mul_sub,
        ← mul_assoc, div_mul_cancel₀ _ hη.ne']
      push_cast
      exact hN k hk
  simpa only [smul_eq_mul, inv_mul_eq_div] using h

end TauCeti.Probability
