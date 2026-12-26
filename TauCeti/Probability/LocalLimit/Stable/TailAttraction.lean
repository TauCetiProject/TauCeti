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
import TauCeti.Probability.Distributions.Stable.TailAttraction
import TauCeti.Probability.LocalLimit.Stable.Lattice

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

For `α ≠ 1`, and for symmetric laws of any index, explicit centering constants are given in
`TauCeti.Probability.LocalLimit.Stable.PowerTail`.

## Proof

This is Gnedenko's theorem in a stable domain of attraction,
`ProbabilityTheory.iIndepFun.localLimit_stable_lattice`, with `a n = n ^ (1 / α)`. The convergence
in distribution is
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails`, and the limit is
not a point mass because `s > 0`.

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
  simp only [stablePDFReal_def]
  refine hindep.localLimit_stable_lattice hident hspan ?_
    (not_isDegenerate_stableMeasure hs m) hconv
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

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
