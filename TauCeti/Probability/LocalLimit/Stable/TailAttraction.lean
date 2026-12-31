/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.Distributions.Stable.TailAttraction
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice

/-!
# Local limit theorems for power tails

Let `X 0, X 1, …` be independent identically distributed real random variables with tails of index
`α ∈ (0, 2)`:

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)`, `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`,

where `s > 0` and `C_α = TauCeti.Probability.stableTailConstant α`. Let `Sₙ = X 0 + ⋯ + X (n - 1)`
and `a n = n ^ (1 / α)`, and let `f` be the density of `stableMeasure α β s m`. If
`(n E[X 0; |X 0| ≤ a n] - b n) / a n` tends to the drift of the Lévy–Khintchine triplet of this law,
then the following holds.

* If the `X i` are integers whose common law has maximal span `d` on `c + dℤ`, then uniformly over
  the `k` in `n c + dℤ`, `a n / d · P(Sₙ = k) - f((k - b n) / a n) → 0`.
* If the common law is nonlattice, then for every `H`, uniformly in the real `x` and in
  `h ∈ [0, H]`, `a n · P(Sₙ ∈ [x, x + h]) - h f((x - b n) / a n) → 0`.

At index one the drift is explicit. If `x P(X 0 > x) → s (1 + β) / π`,
`x P(X 0 < -x) → s (1 - β) / π` and `E[X 0; |X 0| ≤ n] - b n / n → κ`, the location of the limit is
`κ + (2 / π) β s (1 - γ + log s)`, with `γ` Euler's constant. When the tails are not balanced,
`β ≠ 0`, the centering cannot be linear in `n`: the truncated mean `E[X 0; |X 0| ≤ n]` is asymptotic
to `(2 / π) β s log n`, so `b n` is asymptotic to `(2 / π) β s n log n`.

For integer summands with `α ≠ 1`, and with a symmetric law of any index, explicit centering
constants are given in `TauCeti.Probability.LocalLimit.Stable.PowerTail`.

## Proof

These are Gnedenko's theorem in a stable domain of attraction,
`ProbabilityTheory.iIndepFun.localLimit_stable_lattice`, and Stone's theorem,
`ProbabilityTheory.iIndepFun.localLimit_stable_nonlattice`, with `a n = n ^ (1 / α)`. The
convergence in distribution is
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails`, and
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_one` at index one.
The limit is not a point mass because `s > 0`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails`: the lattice theorem for
  `0 < α < 2`.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_tails_one`: its case `α = 1`, with an
  explicit location.
* `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails`: the nonlattice theorem for
  `0 < α < 2`.
* `ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_one`: its case `α = 1`, with
  an explicit location.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §50.
* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
-/

public section

open MeasureTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

variable {α β m κ : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Lattice summands -/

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
  have hβ := abs_le_one_of_tendsto_tails_one hs hright hleft
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ hβ s
    (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s))
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hconv := (hindep.comp (fun _ ↦ Int.cast)
    fun _ ↦ hcast).tendstoInDistribution_stableMeasure_of_tendsto_tails_one
    (fun i ↦ (hident i).comp hcast) hright hleft hb
  simp only [stablePDFReal_def]
  exact hindep.localLimit_stable_lattice hident hspan
    ((eventually_gt_atTop 0).mono fun n hn ↦ Nat.cast_pos.2 hn)
    (not_isDegenerate_stableMeasure hs _) hconv

/-! ### Nonlattice summands -/

/-- **Stone's local limit theorem for power tails.** Let `X 0, X 1, …` be independent identically
distributed real random variables with a nonlattice law, with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`0 < α < 2`, `s > 0` and `C_α = stableTailConstant α`; this forces `|β| ≤ 1`. Write
`Sₙ = X 0 + ⋯ + X (n - 1)` and `a n = n ^ (1 / α)`, and let `b n` be such that
`(n E[X 0; |X 0| ≤ a n] - b n) / a n` converges to the drift of the Lévy–Khintchine triplet of
`stableMeasure α β s m`. Then, uniformly in the real `x` and in `h ∈ [0, H]`,
`a n · P(Sₙ ∈ [x, x + h]) - h f((x - b n) / a n) → 0`, where `f` is the density of
`stableMeasure α β s m`. For `α = 1` the drift is explicit; see
`ProbabilityTheory.iIndepFun.localLimit_nonlattice_of_tendsto_tails_one`. -/
theorem iIndepFun.localLimit_nonlattice_of_tendsto_tails
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ ω, truncate ((n : ℝ) ^ α⁻¹) (X 0 ω) ∂P - b n) /
      (n : ℝ) ^ α⁻¹) atTop
      (𝓝 ((stableLevyTriplet α β).mapAffine (NNReal.coe_ne_zero.2 hs.ne') m).drift)) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s m ((x - b n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have hβ := abs_le_one_of_tendsto_tails hα hs hright hleft
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_stableMeasure (Ioo_subset_Ioc_self hα) hβ s m
  simp only [stablePDFReal_def]
  refine hindep.localLimit_stable_nonlattice hident hlattice ?_
    (not_isDegenerate_stableMeasure hs m)
    (hindep.tendstoInDistribution_stableMeasure_of_tendsto_tails hident hα hs.ne' hright hleft hb) H
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity

/-- **Stone's local limit theorem for power tails of index one.** Let `X 0, X 1, …` be independent
identically distributed real random variables with a nonlattice law, with
`x P(X 0 > x) → s (1 + β) / π` and `x P(X 0 < -x) → s (1 - β) / π` as `x → ∞`, where `s > 0`; this
forces `|β| ≤ 1`. Write `Sₙ = X 0 + ⋯ + X (n - 1)`, and let `b n` be such that
`E[X 0; |X 0| ≤ n] - b n / n → κ`. Then, uniformly in the real `x` and in `h ∈ [0, H]`,
`n · P(Sₙ ∈ [x, x + h]) - h f((x - b n) / n) → 0`, where `f` is the density of the stable law of
index one, skewness `β`, scale `s` and location `κ + (2 / π) β s (1 - γ + log s)`, and `γ` is
Euler's constant. -/
theorem iIndepFun.localLimit_nonlattice_of_tendsto_tails_one
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (hs : 0 < s)
    (hright : Tendsto (fun x : ℝ ↦ x * P.real {ω | x < X 0 ω}) atTop (𝓝 (s * (1 + β) / π)))
    (hleft : Tendsto (fun x : ℝ ↦ x * P.real {ω | X 0 ω < -x}) atTop (𝓝 (s * (1 - β) / π)))
    {b : ℕ → ℝ} (hb : Tendsto (fun n : ℕ ↦ ∫ ω, truncate n (X 0 ω) ∂P - b n / n) atTop (𝓝 κ))
    (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal 1 β s (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s))
          ((x - b n) / n)| ≤ ε := by
  have hβ := abs_le_one_of_tendsto_tails_one hs hright hleft
  have := hindep.isProbabilityMeasure
  have := isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ hβ s
    (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s))
  simp only [stablePDFReal_def]
  exact hindep.localLimit_stable_nonlattice hident hlattice
    ((eventually_gt_atTop 0).mono fun n hn ↦ Nat.cast_pos.2 hn)
    (not_isDegenerate_stableMeasure hs _)
    (hindep.tendstoInDistribution_stableMeasure_of_tendsto_tails_one hident hright hleft hb) H

end ProbabilityTheory
