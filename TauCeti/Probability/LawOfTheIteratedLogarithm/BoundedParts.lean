/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.CenteredTruncation
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.LogLog

/-!
# The second moments of the bounded parts in the Hartman–Wintner law

Let `X k` be identically distributed real random variables with finite variance `σ² > 0` and
truncate `X k` at levels `r k → ∞` with `TauCeti.Probability.centeredTruncation`. The
Hartman–Wintner law uses the levels `r k = η * √(k / log (log k))` for a fixed `η > 0`: it splits
`X k - E[X k]` into the bounded part `Y k`, the centered truncation, which is bounded by
`2 * r k` (`TauCeti.Probability.norm_centeredTruncation_le`), and a residual whose partial sums
are almost surely `o(√(n * log (log n)))`. Eventually in `n`, every `Y k` with `k < n` is then
bounded by `2 * η * √(n / log (log n))`, the form of summand bound under which Kolmogorov's
exponential bounds apply to the sums `∑ k < n, Y k`.
Let `B n = ∑ k < n, E[Y k ^ 2]` be the sum of the second moments of the bounded parts; the
`Y k` are centered, so when the `X k` are moreover independent, `B n` is the variance of the
partial sum `∑ k < n, Y k`, through which Kolmogorov's exponential bounds and his law of the
iterated logarithm act on the bounded parts. Identical distribution alone suffices for
`TauCeti.Probability.tendsto_sum_integral_centeredTruncation_sq_div_of_identDistrib`, which gives
`B n / n → σ²`. This file converts that into the two comparisons the law needs for independent
`X k`:

* a summand bound of order `√(n / log (log n))`, such as `2 * η * √(n / log (log n))`, is
  compared with the scale `√(B (n + 1) / log (log (B (n + 1))))` that Kolmogorov's law of the
  iterated logarithm requires the bounds to be negligible against: their ratio tends to
  `2 * η / σ`, which is small for small `η`;
* the normalisation `√(2 * B n * log (log (B n)))` of Kolmogorov's law for the `Y k` is
  asymptotic to `σ * √(2 * n * log (log n))`, the normalisation of the Hartman–Wintner law.

## Main results

* `TauCeti.Probability.eventually_forall_lt_abs_centeredTruncation_le`: eventually,
  `|Y k| ≤ 2 * η * √(n / log (log n))` for all `k < n`;
* `TauCeti.Probability.tendsto_sqrt_div_log_log_div_sqrt_sum_integral_centeredTruncation_sq`:
  `√(n / log (log n)) / √(B (n + 1) / log (log (B (n + 1)))) → 1 / σ`;
* `TauCeti.Probability.tendsto_sqrt_sum_integral_centeredTruncation_sq_mul_log_log_div`:
  `√(2 * B n * log (log (B n))) / √(2 * n * log (log n)) → σ`.

## References

* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology NNReal

namespace TauCeti.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  [IsFiniteMeasure Q] {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {r : ℕ → ℝ≥0}

/-- Truncate `X k` at the level `η * √(k / log (log k))` with `η ≥ 0`. Eventually in `n`, every
centered truncation with index `k < n` is bounded by `2 * η * √(n / log (log n))`: although
`k / log (log k)` is not monotone, its running maximum is eventually attained at the current
index. -/
theorem eventually_forall_lt_abs_centeredTruncation_le [IsProbabilityMeasure P] {η : ℝ}
    (hη : 0 ≤ η) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ ω,
      |centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω| ≤
        2 * η * √(n / log (log n)) := by
  filter_upwards [TauCeti.eventually_forall_lt_div_log_log_le] with n hn k hk ω
  calc |centeredTruncation (X k) P (η * √(k / log (log k))).toNNReal ω|
      ≤ 2 * (η * √(k / log (log k))).toNNReal := by
        simpa only [Real.norm_eq_abs] using norm_centeredTruncation_le (X := X k) (P := P) _ ω
    _ = 2 * (η * √(k / log (log k))) := by rw [Real.coe_toNNReal _ (by positivity)]
    _ ≤ 2 * η * √(n / log (log n)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hn k hk)) hη) zero_le_two

/-- Let `X k` be identically distributed with a square-integrable `Y` of positive variance `σ²`,
truncate `X k` at levels `r k → ∞`, and let `B n = ∑ k < n, E[Y k ^ 2]` be the sum of the second
moments of the centered truncations `Y k`. Then
`√(n / log (log n)) / √(B (n + 1) / log (log (B (n + 1)))) → 1 / σ`. When the `X k` are also
independent, `B n` is the variance of `∑ k < n, Y k`, and this compares a summand bound of order
`√(n / log (log n))` with the scale `√(B / log (log B))` of Kolmogorov's law of the iterated
logarithm. -/
theorem tendsto_sqrt_div_log_log_div_sqrt_sum_integral_centeredTruncation_sq
    (hident : ∀ k, IdentDistrib (X k) Y P Q) (hY : MemLp Y 2 Q) (hr : Tendsto r atTop atTop)
    (hvar : 0 < Var[Y; Q]) :
    Tendsto (fun n : ℕ ↦ √(n / log (log n)) /
      √((∑ k ∈ Finset.range (n + 1), ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P) /
        log (log (∑ k ∈ Finset.range (n + 1),
          ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P)))) atTop (𝓝 (√Var[Y; Q])⁻¹) := by
  set B : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P
  have hB := tendsto_sum_integral_centeredTruncation_sq_div_of_identDistrib hident hY hr
  -- `B (n + 1) / n → σ²`, from `B (n + 1) / (n + 1) → σ²` and `n / (n + 1) → 1`.
  have hshift : Tendsto (fun n : ℕ ↦ B (n + 1) / n) atTop (𝓝 Var[Y; Q]) := by
    have h := ((tendsto_add_atTop_iff_nat 1).2 hB).div (tendsto_natCast_div_add_atTop (1 : ℝ))
      one_ne_zero
    rw [div_one] at h
    refine h.congr fun n ↦ ?_
    push_cast
    exact div_div_div_cancel_right₀ (by positivity) _ _
  have hratio := (TauCeti.Real.tendsto_div_log_log_div_div_log_log_of_tendsto_div hvar hshift
    tendsto_natCast_atTop_atTop).inv₀ hvar.ne'
  have hlog : Tendsto (fun x : ℝ ↦ log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  rw [← sqrt_inv]
  refine ((continuous_sqrt.tendsto _).comp hratio).congr' ?_
  filter_upwards [(hlog.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [inv_div]
  exact sqrt_div (div_nonneg (Nat.cast_nonneg n) hn.le) _

/-- Let `X k` be identically distributed with a square-integrable `Y` of positive variance `σ²`,
truncate `X k` at levels `r k → ∞`, and let `B n = ∑ k < n, E[Y k ^ 2]` be the sum of the second
moments of the centered truncations `Y k`. Then `√(2 * B n * log (log (B n)))` is asymptotic to
`σ * √(2 * n * log (log n))`. When the `X k` are also independent, `B n` is the variance of
`∑ k < n, Y k` and this is the normalisation of Kolmogorov's law of the iterated logarithm for the
`Y k`. -/
theorem tendsto_sqrt_sum_integral_centeredTruncation_sq_mul_log_log_div
    (hident : ∀ k, IdentDistrib (X k) Y P Q) (hY : MemLp Y 2 Q) (hr : Tendsto r atTop atTop)
    (hvar : 0 < Var[Y; Q]) :
    Tendsto (fun n : ℕ ↦
      √(2 * (∑ k ∈ Finset.range n, ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P) *
        log (log (∑ k ∈ Finset.range n, ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P))) /
      √(2 * n * log (log n))) atTop (𝓝 √Var[Y; Q]) := by
  have hratio := TauCeti.Real.tendsto_mul_log_log_div_mul_log_log_of_tendsto_div hvar
    (tendsto_sum_integral_centeredTruncation_sq_div_of_identDistrib hident hY hr)
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℝ ↦ log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  refine ((continuous_sqrt.tendsto _).comp hratio).congr' ?_
  filter_upwards [(hlog.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [mul_assoc, mul_assoc (2 : ℝ), ← sqrt_div' _ (mul_nonneg two_pos.le
    (mul_nonneg (Nat.cast_nonneg n) hn.le)), mul_div_mul_left _ _ two_ne_zero]

end TauCeti.Probability
