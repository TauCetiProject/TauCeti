/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.PSeries.Truncated
import TauCeti.Analysis.SpecificLimits.Kronecker
import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Independence.Growth
import TauCeti.Probability.IndependentSeries.TwoSeries

/-!
# The Marcinkiewicz–Zygmund strong law

Let `X 0, X 1, …` be independent, identically distributed real random variables with partial
sums `Sₙ = X 0 + ⋯ + X (n - 1)`, and let `0 < p < 2`. The **Marcinkiewicz–Zygmund strong law**
says that `Sₙ / n ^ (1 / p) → 0` almost surely if and only if `E |X 0| ^ p < ∞` and, when
`p ≥ 1`, `E X 0 = 0`. For `p = 1` this is the strong law of large numbers together with its
converse. Smaller `p` need a weaker moment condition but a faster-growing norming sequence, and
larger `p` give a rate of convergence in the strong law.

Necessity holds for every `p > 0`. Since `X n = S (n + 1) - S n`, almost sure convergence of
`Sₙ / n ^ (1 / p)` to `0` forces `|X n| ^ p / n → 0` almost surely, and for independent
identically distributed variables this happens only when `|X 0| ^ p` is integrable
(`ProbabilityTheory.iIndepFun.ae_tendsto_div_natCast_iff_integrable`). For `p ≥ 1` the variable
`X 0` is then integrable and `Sₙ / n` tends both to `E X 0`, by the strong law, and to `0`.

For `p = 1` sufficiency is the strong law `ProbabilityTheory.strong_law_ae_real`. For
sufficiency with `p ≠ 1`, truncate `X k` at the level `k ^ (1 / p)`. Integrability of
`|X 0| ^ p` gives `|X k| ^ p / k → 0`, so almost surely only finitely many terms are changed.
The rescaled truncations `Y k / k ^ (1 / p)` are bounded and independent; their variances are
summable, and so are their means, using `E X 0 = 0` when `p > 1`. Both sums are controlled by
`E |X 0| ^ p` through the truncated `p`-series estimates of `TauCeti.Analysis.PSeries.Truncated`.
Kolmogorov's two-series theorem makes `∑ Y k / k ^ (1 / p)` converge almost surely, and
Kronecker's lemma turns this into `(∑_{k<n} Y k) / n ^ (1 / p) → 0`.

## Main results

* `TauCeti.Probability.integrable_abs_rpow_of_ae_tendsto_partialSum_div_rpow`: for `p > 0`, if
  `Sₙ / n ^ (1 / p) → 0` almost surely, then `|X 0| ^ p` is integrable.
* `TauCeti.Probability.integral_eq_zero_of_ae_tendsto_partialSum_div_rpow`: for `p ≥ 1`, if
  `Sₙ / n ^ (1 / p) → 0` almost surely, then `E X 0 = 0`.
* `TauCeti.Probability.ae_tendsto_partialSum_div_rpow_of_integrable`: for `0 < p < 2`, the
  moment conditions imply `Sₙ / n ^ (1 / p) → 0` almost surely.
* `TauCeti.Probability.ae_tendsto_partialSum_div_rpow_iff`: the Marcinkiewicz–Zygmund strong
  law.

## References

* J. Marcinkiewicz and A. Zygmund, *Sur les fonctions indépendantes*, Fund. Math. 29 (1937),
  60–90.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Theorem 2.5.12 and
  Exercise 2.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open Real (truncate measurable_truncate abs_truncate_le truncate_apply truncate_of_abs_le)

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ}

/-- If `s n / n ^ (1 / p) → 0`, then the increments satisfy `|s (n + 1) - s n| ^ p / n → 0`. -/
private theorem tendsto_abs_sub_rpow_div_of_tendsto_div_rpow {s : ℕ → ℝ} (hp : 0 < p)
    (h : Tendsto (fun n : ℕ ↦ s n / (n : ℝ) ^ (1 / p)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ |s (n + 1) - s n| ^ p / n) atTop (𝓝 0) := by
  -- First `|s (n + 1) - s n| / n ^ (1 / p) → 0`, as `(n + 1) ^ (1 / p) ≤ 2 ^ (1 / p) n ^ (1 / p)`.
  have hu : Tendsto (fun n : ℕ ↦ |s (n + 1) - s n| / (n : ℝ) ^ (1 / p)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 ^ (1 / p) * |s (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (1 / p)| +
        |s n / (n : ℝ) ^ (1 / p)|) atTop (𝓝 0) := by
      simpa using ((h.comp (tendsto_add_atTop_nat 1)).abs.const_mul (2 ^ (1 / p))).add h.abs
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    have hn0' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    have hsucc : ((n + 1 : ℕ) : ℝ) ^ (1 / p) ≤ 2 ^ (1 / p) * (n : ℝ) ^ (1 / p) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      gcongr
      push_cast
      linarith
    rw [div_le_iff₀ hn0, add_mul, abs_div, abs_div, abs_of_pos hn0, abs_of_pos hn0',
      div_mul_cancel₀ _ hn0.ne']
    calc |s (n + 1) - s n| ≤ |s (n + 1)| + |s n| := abs_sub _ _
      _ = |s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p) * ((n + 1 : ℕ) : ℝ) ^ (1 / p) + |s n| := by
        rw [div_mul_cancel₀ _ hn0'.ne']
      _ ≤ |s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p) * (2 ^ (1 / p) * (n : ℝ) ^ (1 / p)) +
          |s n| := by gcongr
      _ = 2 ^ (1 / p) * (|s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p)) * (n : ℝ) ^ (1 / p) +
          |s n| := by ring
  -- Then raise to the power `p`, using `(n ^ (1 / p)) ^ p = n`.
  have hpow := hu.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hpow
  refine hpow.congr fun n ↦ ?_
  rw [Real.div_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- **Necessity of the moment condition.** For independent identically distributed real random
variables and `p > 0`, if `Sₙ / n ^ (1 / p) → 0` almost surely, then `E |X 0| ^ p < ∞`. -/
theorem integrable_abs_rpow_of_ae_tendsto_partialSum_div_rpow (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ) ^ (1 / p)) atTop (𝓝 0)) :
    Integrable (fun ω ↦ |X 0 ω| ^ p) μ := by
  have hmeas : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  refine ((hind.comp (fun _ x ↦ |x| ^ p) fun _ ↦ hmeas).ae_tendsto_div_natCast_iff_integrable
    fun i ↦ (hid i).comp hmeas).1 ?_
  filter_upwards [h] with ω hω
  simpa only [Function.comp_apply, partialSum_succ, add_sub_cancel_left] using
    tendsto_abs_sub_rpow_div_of_tendsto_div_rpow hp hω

/-- **Necessity of centring.** For independent identically distributed real random variables
and `p ≥ 1`, if `Sₙ / n ^ (1 / p) → 0` almost surely, then `E X 0 = 0`. -/
theorem integral_eq_zero_of_ae_tendsto_partialSum_div_rpow (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 1 ≤ p)
    (h : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ) ^ (1 / p)) atTop (𝓝 0)) :
    μ[X 0] = 0 := by
  have := hind.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  -- `E |X 0| ^ p < ∞` with `p ≥ 1` makes `X 0` integrable.
  have hint : Integrable (X 0) μ := by
    refine MemLp.integrable (q := .ofReal p) (by simpa using hp) <|
      (integrable_norm_rpow_iff (hid 0).aemeasurable_fst.aestronglyMeasurable (by simpa using hp0)
        ENNReal.ofReal_ne_top).1 ?_
    simpa [ENNReal.toReal_ofReal hp0.le] using
      integrable_abs_rpow_of_ae_tendsto_partialSum_div_rpow X hind hid hp0 h
  -- Since `n ^ (1 / p) ≤ n`, the averages `Sₙ / n` also tend to `0`.
  have hzero : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / n) atTop (𝓝 0) := by
    filter_upwards [h] with ω hω
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hω.norm)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
    have hle : (n : ℝ) ^ (1 / p) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 ((div_le_one (by linarith)).2 hp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, partialSum_apply, Nat.abs_cast,
      abs_of_pos hpos]
    gcongr
  obtain ⟨ω, h₁, h₂⟩ :=
    ((strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij) hid).and hzero).exists
  exact tendsto_nhds_unique h₁ h₂

/-- The level `k ^ (1 / p)` is exceeded by `|x|` exactly when `k` is exceeded by `|x| ^ p`. -/
private theorem abs_le_natCast_rpow_one_div_iff (hp : 0 < p) (k : ℕ) (x : ℝ) :
    |x| ≤ (k : ℝ) ^ (1 / p) ↔ |x| ^ p ≤ k := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (abs_nonneg x) (Nat.cast_nonneg k) hp]

/-- The quotient `|x| / k ^ (1 / p)` is `(|x| ^ p / k) ^ (1 / p)`. -/
private theorem abs_div_natCast_rpow_one_div (hp : 0 < p) (k : ℕ) (x : ℝ) :
    |x| / (k : ℝ) ^ (1 / p) = (|x| ^ p / k) ^ (1 / p) := by
  rw [Real.div_rpow (by positivity) (Nat.cast_nonneg k), one_div,
    Real.rpow_rpow_inv (abs_nonneg x) hp.ne']

/-- The truncation of `x` at the level `k ^ (1 / p)`, rescaled by that level, has absolute value
`(|x| ^ p / k) ^ (1 / p)` when `|x| ^ p ≤ k` and vanishes otherwise. -/
private theorem abs_truncate_div_natCast_rpow (hp : 0 < p) (k : ℕ) (x : ℝ) :
    |truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p)| =
      if |x| ^ p ≤ k then (|x| ^ p / k) ^ (1 / p) else 0 := by
  simp only [truncate_apply, abs_le_natCast_rpow_one_div_iff hp]
  split_ifs
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (1 / p)),
      abs_div_natCast_rpow_one_div hp]
  · simp

/-- The part of `x` discarded by the truncation at the level `k ^ (1 / p)`, rescaled by that
level, has absolute value `(|x| ^ p / k) ^ (1 / p)` when `k < |x| ^ p` and vanishes otherwise. -/
private theorem abs_sub_truncate_div_natCast_rpow (hp : 0 < p) (k : ℕ) (x : ℝ) :
    |x - truncate ((k : ℝ) ^ (1 / p)) x| / (k : ℝ) ^ (1 / p) =
      if (k : ℝ) < |x| ^ p then (|x| ^ p / k) ^ (1 / p) else 0 := by
  simp only [truncate_apply, abs_le_natCast_rpow_one_div_iff hp]
  by_cases h : |x| ^ p ≤ k
  · simp [h, not_lt.2 h]
  · simp only [h, not_le.1 h, ↓reduceIte, sub_zero]
    exact abs_div_natCast_rpow_one_div hp k x

/-- For `p < 2`, the squares of the rescaled truncations of `x` add up to at most a constant
multiple of `|x| ^ p`. -/
private theorem sum_sq_truncate_div_natCast_rpow_le (hp : 0 < p) (hp2 : p < 2) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, (truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p)) ^ 2 ≤
      2 / p / (2 / p - 1) * |x| ^ p := by
  have hterm (k : ℕ) : (truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p)) ^ 2 =
      if |x| ^ p ≤ k then (|x| ^ p / k) ^ (2 / p) else 0 := by
    rw [← sq_abs, abs_truncate_div_natCast_rpow hp]
    split_ifs
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    · simp
  simp_rw [hterm, ← sum_filter]
  exact sum_range_filter_le_div_rpow_le (by rw [lt_div_iff₀ hp]; linarith) (by positivity) n

/-- For `p < 1`, the absolute values of the rescaled truncations of `x` add up to at most a
constant multiple of `|x| ^ p`. -/
private theorem sum_abs_truncate_div_natCast_rpow_le (hp : 0 < p) (hp1 : p < 1) (n : ℕ)
    (x : ℝ) : ∑ k ∈ range n, |truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p)| ≤
      1 / p / (1 / p - 1) * |x| ^ p := by
  simp_rw [abs_truncate_div_natCast_rpow hp, ← sum_filter]
  exact sum_range_filter_le_div_rpow_le (by rw [lt_div_iff₀ hp]; linarith) (by positivity) n

/-- For `p > 1`, the rescaled parts of `x` discarded by the truncations add up to at most a
constant multiple of `|x| ^ p`. -/
private theorem sum_abs_sub_truncate_div_natCast_rpow_le (hp : 1 < p) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, |x - truncate ((k : ℝ) ^ (1 / p)) x| / (k : ℝ) ^ (1 / p) ≤
      |x| ^ p / (1 - 1 / p) := by
  simp_rw [abs_sub_truncate_div_natCast_rpow (by linarith : 0 < p), ← sum_filter]
  exact sum_range_filter_lt_div_rpow_le (by positivity) ((div_lt_one (by linarith)).2 hp)
    (by positivity) n

/-- For `p < 2`, the truncations of identically distributed `X k` at the levels `k ^ (1 / p)`,
rescaled by these levels, have summable variances when `E |X 0| ^ p < ∞`. -/
private theorem summable_variance_truncate_div_natCast_rpow [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p) (hp2 : p < 2)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ p) μ) :
    Summable fun k : ℕ ↦
      variance (fun ω ↦ truncate ((k : ℝ) ^ (1 / p)) (X k ω) / (k : ℝ) ^ (1 / p)) μ := by
  let φ (k : ℕ) (x : ℝ) : ℝ := truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p)
  have hφ (k : ℕ) : Measurable (φ k) := (measurable_truncate _).div_const _
  have hX0 : AEMeasurable (X 0) μ := (hid 0).aemeasurable_snd
  -- Each variance is at most the second moment of the rescaled truncation of `X 0`.
  refine (summable_integral_of_ae_sum_range_le (f := fun k ω ↦ φ k (X 0 ω) ^ 2)
    (fun k ↦ ((hφ k).pow_const 2).comp_aemeasurable hX0 |>.aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) (hint.const_mul _)
    fun n ↦ ae_of_all _ fun ω ↦ sum_sq_truncate_div_natCast_rpow_le hp hp2 n (X 0 ω)
    ).of_nonneg_of_le (fun _ ↦ variance_nonneg _ _) fun k ↦
      ((hid k).comp (hφ k)).variance_eq.trans_le
        (variance_le_expectation_sq ((hφ k).comp_aemeasurable hX0).aestronglyMeasurable)

/-- For `p ≠ 1`, the truncations of identically distributed `X k` at the levels `k ^ (1 / p)`,
rescaled by these levels, have absolutely summable means when `E |X 0| ^ p < ∞` and, for
`p > 1`, `E X 0 = 0`. -/
private theorem summable_abs_integral_truncate_div_natCast_rpow [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p) (hp1 : p ≠ 1)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ p) μ) (hmean : 1 ≤ p → μ[X 0] = 0) :
    Summable fun k : ℕ ↦
      |∫ ω, truncate ((k : ℝ) ^ (1 / p)) (X k ω) / (k : ℝ) ^ (1 / p) ∂μ| := by
  have hc0 (k : ℕ) : (0 : ℝ) ≤ (k : ℝ) ^ (1 / p) := by positivity
  have hX0 : AEMeasurable (X 0) μ := (hid 0).aemeasurable_snd
  -- By identical distribution, these are the means of the rescaled truncations of `X 0`.
  have hmean_eq (k : ℕ) : ∫ ω, truncate ((k : ℝ) ^ (1 / p)) (X k ω) / (k : ℝ) ^ (1 / p) ∂μ =
      ∫ ω, truncate ((k : ℝ) ^ (1 / p)) (X 0 ω) / (k : ℝ) ^ (1 / p) ∂μ :=
    ((hid k).comp ((measurable_truncate _).div_const _)).integral_eq
  simp_rw [hmean_eq]
  rcases hp1.lt_or_gt with hp1 | hp1
  · -- For `p < 1`, bound each mean by the mean of the absolute value.
    exact (summable_integral_of_ae_sum_range_le
      (f := fun k ω ↦ |truncate ((k : ℝ) ^ (1 / p)) (X 0 ω) / (k : ℝ) ^ (1 / p)|)
      (fun k ↦ (continuous_abs.measurable.comp ((measurable_truncate _).div_const _)
        ).comp_aemeasurable hX0 |>.aestronglyMeasurable)
      (fun _ ↦ ae_of_all _ fun _ ↦ abs_nonneg _) (hint.const_mul _)
      fun n ↦ ae_of_all _ fun ω ↦ sum_abs_truncate_div_natCast_rpow_le hp hp1 n (X 0 ω)
      ).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun _ ↦ abs_integral_le_integral_abs
  -- For `p > 1`, since `E X 0 = 0`, each mean is minus the mean of the discarded part.
  have hX0i : Integrable (X 0) μ := by
    refine MemLp.integrable (q := .ofReal p) (by simpa using hp1.le) <|
      (integrable_norm_rpow_iff hX0.aestronglyMeasurable (by simpa using hp)
        ENNReal.ofReal_ne_top).1 ?_
    simpa [ENNReal.toReal_ofReal hp.le] using hint
  refine (summable_integral_of_ae_sum_range_le
    (f := fun k ω ↦ |X 0 ω - truncate ((k : ℝ) ^ (1 / p)) (X 0 ω)| / (k : ℝ) ^ (1 / p))
    (fun k ↦ ((continuous_abs.measurable.comp (measurable_id.sub (measurable_truncate _))
      ).div_const _).comp_aemeasurable hX0 |>.aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun _ ↦ div_nonneg (abs_nonneg _) (hc0 k)) (hint.div_const _)
    fun n ↦ ae_of_all _ fun ω ↦ sum_abs_sub_truncate_div_natCast_rpow_le hp1 n (X 0 ω)
    ).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  have htr : Integrable (fun ω ↦ truncate ((k : ℝ) ^ (1 / p)) (X 0 ω)) μ :=
    .of_bound ((measurable_truncate _).comp_aemeasurable hX0).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ abs_truncate_le (hc0 k) _)
  have hdisc : Integrable (fun ω ↦
      (X 0 ω - truncate ((k : ℝ) ^ (1 / p)) (X 0 ω)) / (k : ℝ) ^ (1 / p)) μ :=
    (hX0i.sub htr).div_const _
  have hsplit : (fun ω ↦ truncate ((k : ℝ) ^ (1 / p)) (X 0 ω) / (k : ℝ) ^ (1 / p)) =
      fun ω ↦ X 0 ω / (k : ℝ) ^ (1 / p) -
        (X 0 ω - truncate ((k : ℝ) ^ (1 / p)) (X 0 ω)) / (k : ℝ) ^ (1 / p) := by
    ext ω
    ring
  rw [hsplit, integral_sub (hX0i.div_const _) hdisc, integral_div, hmean hp1.le, zero_div,
    zero_sub, abs_neg]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp only [abs_div, abs_of_nonneg (hc0 k)]

/-- If `E |X 0| ^ p < ∞` for identically distributed `X k`, then almost surely the truncation of
`X k` at the level `k ^ (1 / p)` changes only finitely many terms, since `|X k| ^ p / k → 0`. -/
private theorem ae_eventually_truncate_natCast_rpow_eq {X : ℕ → Ω → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ p) μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop, truncate ((k : ℝ) ^ (1 / p)) (X k ω) = X k ω := by
  have hmeas : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  filter_upwards [ae_tendsto_div_natCast_of_identDistrib (X := fun k ω ↦ |X k ω| ^ p)
    (fun k ↦ (hid k).comp hmeas) hint] with ω hω
  filter_upwards [hω.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with k hk hk0
  refine truncate_of_abs_le ((abs_le_natCast_rpow_one_div_iff hp k _).2 ?_)
  exact ((div_lt_one (by exact_mod_cast hk0)).1 hk).le

/-- **Sufficiency in the Marcinkiewicz–Zygmund strong law.** For independent identically
distributed real random variables and `0 < p < 2`, if `E |X 0| ^ p < ∞` and, when `p ≥ 1`,
`E X 0 = 0`, then `Sₙ / n ^ (1 / p) → 0` almost surely. -/
theorem ae_tendsto_partialSum_div_rpow_of_integrable (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p) (hp2 : p < 2)
    (hint : Integrable (fun ω ↦ |X 0 ω| ^ p) μ) (hmean : 1 ≤ p → μ[X 0] = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ) ^ (1 / p)) atTop (𝓝 0) := by
  have := hind.isProbabilityMeasure
  -- At `p = 1` this is the strong law of large numbers.
  rcases eq_or_ne p 1 with rfl | hp1
  · have hX0 : Integrable (X 0) μ :=
      (integrable_norm_iff (hid 0).aemeasurable_fst.aestronglyMeasurable).1 (by simpa using hint)
    filter_upwards [strong_law_ae_real X hX0 (fun _ _ hij ↦ hind.indepFun hij) hid] with ω hω
    simpa [partialSum_apply, hmean le_rfl] using hω
  -- Otherwise, by the two-series theorem, the truncations `Y k` of `X k` at the levels
  -- `k ^ (1 / p)` make the series `∑ Y k / k ^ (1 / p)` converge almost surely.
  have hc0 (k : ℕ) : (0 : ℝ) ≤ (k : ℝ) ^ (1 / p) := by positivity
  have hφ (k : ℕ) : Measurable fun x ↦ truncate ((k : ℝ) ^ (1 / p)) x / (k : ℝ) ^ (1 / p) :=
    (measurable_truncate _).div_const _
  have hL2 (k : ℕ) :
      MemLp (fun ω ↦ truncate ((k : ℝ) ^ (1 / p)) (X k ω) / (k : ℝ) ^ (1 / p)) 2 μ := by
    refine MemLp.of_bound ((hφ k).comp_aemeasurable (hid k).aemeasurable_fst).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hc0 k)]
    exact div_le_one_of_le₀ (abs_truncate_le (hc0 k) _) (hc0 k)
  have hser := ae_exists_tendsto_partialSum_of_summable_variance _ (hind.comp _ hφ) hL2
    ⟨_, (summable_abs_integral_truncate_div_natCast_rpow hid hp hp1 hint hmean).of_abs.hasSum
      |>.tendsto_sum_nat⟩ (summable_variance_truncate_div_natCast_rpow hid hp hp2 hint)
  have hc_top : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / p)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hser, ae_eventually_truncate_natCast_rpow_eq hid hp hint] with ω ⟨l, hl⟩ hω
  -- Kronecker's lemma gives `(∑_{i<n} Y i) / n ^ (1 / p) → 0`.
  have hK : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, truncate ((i : ℝ) ^ (1 / p)) (X i ω)) /
      (n : ℝ) ^ (1 / p)) atTop (𝓝 0) :=
    tendsto_sum_div_of_tendsto_sum_div (fun a b hab ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.2 hab) (by positivity)) hc_top (s := l)
      (by simpa only [partialSum_apply, Function.comp_apply] using hl)
  -- The parts discarded by the truncation have an eventually constant sum.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  have hD : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (X i ω - truncate ((i : ℝ) ^ (1 / p)) (X i ω))) /
      (n : ℝ) ^ (1 / p)) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := ∑ i ∈ range N,
      (X i ω - truncate ((i : ℝ) ^ (1 / p)) (X i ω)))).div_atTop hc_top).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← sum_range_add_sum_Ico _ hn,
      sum_eq_zero (s := Ico N n) fun i hi ↦ by rw [hN i (mem_Ico.1 hi).1, sub_self], add_zero]
  have hKD := hK.add hD
  rw [add_zero] at hKD
  refine hKD.congr fun n ↦ ?_
  rw [← add_div, ← sum_add_distrib, partialSum_apply]
  simp only [add_sub_cancel]

/-- **The Marcinkiewicz–Zygmund strong law.** For independent identically distributed real
random variables and `0 < p < 2`, the normalized partial sums `Sₙ / n ^ (1 / p)` tend to `0`
almost surely if and only if `E |X 0| ^ p < ∞` and, when `p ≥ 1`, `E X 0 = 0`. For `p = 1` this
is the strong law of large numbers together with its converse. -/
theorem ae_tendsto_partialSum_div_rpow_iff (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hp : 0 < p) (hp2 : p < 2) :
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ) ^ (1 / p)) atTop (𝓝 0)) ↔
      Integrable (fun ω ↦ |X 0 ω| ^ p) μ ∧ (1 ≤ p → μ[X 0] = 0) :=
  ⟨fun h ↦ ⟨integrable_abs_rpow_of_ae_tendsto_partialSum_div_rpow X hind hid hp h,
      fun hp1 ↦ integral_eq_zero_of_ae_tendsto_partialSum_div_rpow X hind hid hp1 h⟩,
    fun h ↦ ae_tendsto_partialSum_div_rpow_of_integrable X hind hid hp hp2 h.1 h.2⟩

end TauCeti.Probability
