/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.TailAttraction
import TauCeti.Probability.LocalLimit.Norming
import TauCeti.Probability.LocalLimit.Stable.CharFun
import TauCeti.Topology.Algebra.Order.Field

/-!
# The lattice local limit theorem for power tails

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, with tails of index `α ∈ (0, 2)`:

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)`, `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`,

where `s > 0` and `C_α = TauCeti.Probability.stableTailConstant α`. Let `Sₙ = X 0 + ⋯ + X (n - 1)`
and `a n = n ^ (1 / α)`, and let `f` be the density of `stableMeasure α β s m`. If
`(n E[X 0; |X 0| ≤ a n] - b n) / a n` tends to the drift of the Lévy–Khintchine triplet of this law,
then uniformly over the `k` in `n c + dℤ`,

`a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`.

At index one the drift is explicit. If `x P(X 0 > x) → s (1 + β) / π`,
`x P(X 0 < -x) → s (1 - β) / π` and `E[X 0; |X 0| ≤ n] - b n / n → κ`, the location of the limit is
`κ + (2 / π) β s (1 - γ + log s)`, with `γ` Euler's constant. When the tails are not balanced,
`β ≠ 0`, the centering cannot be linear in `n`: the truncated mean `E[X 0; |X 0| ≤ n]` is asymptotic
to `(2 / π) β s log n`, so `b n` is asymptotic to `(2 / π) β s n log n`.

## Proof

This is the general lattice theorem
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution` with
`a n = n ^ (1 / α)`. The convergence in distribution is
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails`. The bound
for the characteristic functions on `|t| ≤ δ a n` is `1` for `|t| ≤ 1`, and
`exp (-c' |t| ^ (α / 2))` beyond, by
`ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails`: the theorem for `0 < α < 2`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_one`: the case `α = 1`, with an
  explicit location.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §50.
-/

public section

open MeasureTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

variable {α β m κ : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The tail hypotheses of the local limit theorem force `|β| ≤ 1`. -/
private theorem abs_le_one_of_tendsto_tails {A B : ℝ → Set Ω} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real (A x)) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real (B x)) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) : |β| ≤ 1 := by
  have hnonneg (A : ℝ → Set Ω) : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ α * P.real (A x) := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  exact abs_le_one_of_tendsto_mul_one_add_of_tendsto_mul_one_sub
    (mul_pos (stableTailConstant_pos hα) (rpow_pos_of_pos (NNReal.coe_pos.2 hs) α))
    (hnonneg A) (hnonneg B) hright hleft

/-- **The lattice local limit theorem for power tails.** Let `X 0, X 1, …` be independent
identically distributed integer random variables whose law has maximal span `d` on `c + dℤ`, with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`0 < α < 2`, `s > 0` and `C_α = stableTailConstant α`; this forces `|β| ≤ 1`. Write
`a n = n ^ (1 / α)`, and let `b n` be such that `(n E[X 0; |X 0| ≤ a n] - b n) / a n` converges to
the drift of the Lévy–Khintchine triplet of `stableMeasure α β s m`. Then, uniformly over the
integers `k` in `n c + dℤ`,
`a n / d · P(X 0 + ⋯ + X (n - 1) = k) - f((k - b n) / a n) → 0`, where `f` is the density of
`stableMeasure α β s m`. For `α = 1` the drift is explicit; see
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_one`. -/
theorem iIndepFun.localLimit_lattice_of_tendsto_tails
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ ω, truncate ((n : ℝ) ^ α⁻¹) (X 0 ω : ℝ) ∂P - b n) /
      (n : ℝ) ^ α⁻¹) atTop
      (𝓝 ((stableLevyTriplet α β).mapAffine (NNReal.coe_ne_zero.2 hs.ne') m).drift)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s m ((k - b n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hα' := Ioo_subset_Ioc_self hα
  have hβ := abs_le_one_of_tendsto_tails hα hs hright hleft
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_stableMeasure hα' hβ s m
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := hindep.comp (fun _ ↦ Int.cast) fun _ ↦ hcast
  have hident' (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp hcast
  have hconv := hindep'.tendstoInDistribution_stableMeasure_of_tendsto_tails hident' hα hs.ne'
    hright hleft hb
  obtain ⟨δ, hδ, c', hc', hbound⟩ := hindep'.exists_norm_charFun_pow_le_exp hident'
    (isStableLawWithIndex_stableMeasure hα' hβ hs m) hconv one_half_lt_one
  have hρ : 0 < 1 / 2 * α := mul_pos one_half_pos hα.1
  simp only [stablePDFReal_def]
  refine hindep.localLimit_lattice_of_tendstoInDistribution hident hspan
    ((tendsto_rpow_atTop (inv_pos.2 hα.1)).comp tendsto_natCast_atTop_atTop) hconv hδ
    (G := fun t ↦ (Icc (-1) 1).indicator (fun _ ↦ 1) t +
      Real.exp (-(c' * |t| ^ (1 / 2 * α)))) ?_ ?_
  · refine ((integrable_indicator_iff measurableSet_Icc).2
      continuousOn_const.integrableOn_Icc).add ?_
    have hexp := (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := 0) hρ).2
      ⟨by norm_num, hc'⟩
    simpa only [rpow_zero, one_mul, neg_mul] using hexp
  · filter_upwards [hbound] with n hn t ht
    by_cases ht1 : t ∈ Icc (-1) 1
    · have hφ := pow_le_one₀ (n := n) (norm_nonneg _)
        (norm_charFun_le_one (μ := P.map fun ω ↦ (X 0 ω : ℝ)) (t / (n : ℝ) ^ α⁻¹))
      rw [indicator_of_mem ht1]
      exact hφ.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · rw [indicator_of_notMem ht1, zero_add]
      exact hn t (not_le.1 fun h ↦ ht1 (abs_le.1 h)).le
        (by rwa [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ α⁻¹)])

/-- **The lattice local limit theorem for power tails of index one.** Let `X 0, X 1, …` be
independent identically distributed integer random variables whose law has maximal span `d` on
`c + dℤ`, with `x P(X 0 > x) → s (1 + β) / π` and `x P(X 0 < -x) → s (1 - β) / π` as `x → ∞`, where
`s > 0`; this forces `|β| ≤ 1`. Let `b n` be such that `E[X 0; |X 0| ≤ n] - b n / n → κ`. Then,
uniformly over the integers `k` in `n c + dℤ`,
`n / d · P(X 0 + ⋯ + X (n - 1) = k) - f((k - b n) / n) → 0`, where `f` is the density of the stable
law of index one, skewness `β`, scale `s` and location `κ + (2 / π) β s (1 - γ + log s)`, and `γ` is
Euler's constant. -/
theorem iIndepFun.localLimit_lattice_of_tendsto_tails_one
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x * P.real {ω | x < X 0 ω}) atTop (𝓝 (s * (1 + β) / π)))
    (hleft : Tendsto (fun x : ℝ ↦ x * P.real {ω | X 0 ω < -x}) atTop (𝓝 (s * (1 - β) / π)))
    {b : ℕ → ℝ} (hb : Tendsto (fun n : ℕ ↦ ∫ ω, truncate n (X 0 ω : ℝ) ∂P - b n / n) atTop (𝓝 κ)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal 1 β s (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s))
          ((k - b n) / n)| ≤ ε := by
  have hα : (1 : ℝ) ∈ Ioo 0 2 := ⟨one_pos, one_lt_two⟩
  have hright' : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant 1 * (s : ℝ) ^ (1 : ℝ) * (1 + β))) := by
    simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hright
  have hleft' : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant 1 * (s : ℝ) ^ (1 : ℝ) * (1 - β))) := by
    simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hleft
  have h := hindep.localLimit_lattice_of_tendsto_tails hident hspan hα hs hright' hleft'
    (m := κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s)) (b := b) ?_
  · simpa only [inv_one, rpow_one] using h
  rw [mapAffine_stableLevyTriplet_one_drift (abs_le_one_of_tendsto_tails hα hs hright' hleft')
    hs.ne']
  refine (hb.congr' ?_).trans_eq (congrArg 𝓝 (by ring))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [inv_one, rpow_one]
  field_simp

end ProbabilityTheory
