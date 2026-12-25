/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.LocalLimit.Norming
import TauCeti.Probability.LocalLimit.Stable.CharFun

/-!
# The lattice local limit theorem for tails of order `x⁻²`

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, with sums `S n`, and suppose that `x² P(|X 0| > x) → v > 0`. The
variance is infinite, and `(S n - n E[X 0]) / √(n log n)` converges in distribution to `N(0, v)`.
This file proves the local form of this convergence: uniformly over the `k` in `n c + dℤ`,

`√(n log n) / d · P(S n = k) - g((k - n E[X 0]) / √(n log n)) → 0`,

where `g` is the density of `N(0, v)`. The norming is larger than the `√n` of a finite variance by
the slowly varying factor `√(log n)`, so in particular `√n P(S n = k) → 0` uniformly in `k`.

This is the general lattice theorem
`ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendstoInDistribution`. The convergence in
distribution is the central limit theorem for tails of order `x⁻²`, and the bound on the
characteristic function is the one that holds in the domain of attraction of every stable law, here
of index `2`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_sq_mul_tail`: the local limit theorem
  above.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The lattice local limit theorem for tails of order `x⁻²`.** Let `X 0, X 1, …` be independent
identically distributed integer random variables whose law has maximal span `d` on `c + dℤ`, with
`x² P(|X 0| > x) → v > 0` as `x → ∞`. Then, uniformly over the integers `k` in `n c + dℤ`,
`√(n log n) / d · P(X 0 + ⋯ + X (n - 1) = k) - g((k - n E[X 0]) / √(n log n)) → 0`, where `g` is the
density of `N(0, v)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_lattice_of_tendsto_sq_mul_tail
    {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) {v : ℝ≥0} (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(X 0 ω : ℝ)|}) atTop (𝓝 v)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |√(n * Real.log n) / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        gaussianPDFReal 0 v ((k - n * ∫ ω, (X 0 ω : ℝ) ∂P) / √(n * Real.log n))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := hindep.comp (fun _ ↦ Int.cast) fun _ ↦ hcast
  have hident' (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp hcast
  have hconv := hindep'.tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail hident' htail
  have ha : Tendsto (fun n : ℕ ↦ √(n * Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_mul_log_atTop.comp tendsto_natCast_atTop_atTop
  -- A stable law of index `2` gives the bound `exp (-κ |t|)` for `1 ≤ |t| ≤ δ a n`.
  obtain ⟨δ, hδ, κ, hκ, hbound⟩ := hindep'.exists_norm_charFun_pow_le_exp hident'
    (isStableLawWithIndex_two_gaussianReal 0 hv) hconv one_half_lt_one
  have hG : Integrable fun t : ℝ ↦ (Icc (-1 : ℝ) 1).indicator 1 t + Real.exp (-(κ * |t|)) := by
    refine ((integrable_indicator_iff measurableSet_Icc).2
      continuousOn_const.integrableOn_Icc).add ?_
    simpa using (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := 0) (b := κ)
      one_pos).2 ⟨by norm_num, hκ⟩
  rw [← charFunDensity_gaussianReal]
  refine hindep.localLimit_lattice_of_tendstoInDistribution hident hspan ha hconv hδ hG ?_
  filter_upwards [hbound] with n hn t ht
  rcases le_or_gt 1 |t| with h1 | h1
  · refine (hn t h1 (ht.trans (by gcongr; exact le_abs_self _))).trans ?_
    rw [one_div_mul_cancel two_ne_zero, Real.rpow_one]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  · rw [indicator_of_mem (abs_le.1 h1.le)]
    refine (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
    simp [(Real.exp_pos _).le]

end TauCeti.Probability
