/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.InfinitelyDivisible.Stable
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.NormalAttraction
import TauCeti.Probability.LocalLimit.Norming

/-!
# The lattice local limit theorem for normal attraction to a stable law

Let `X 0, X 1, …` be independent identically distributed integer random variables whose common law
has maximal span `d` on `c + dℤ`, let `φ` be its characteristic function, and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that `φ` agrees to first order at the origin with the
characteristic function `ψ` of a stable law `ν = stableMeasure α β s m` of positive scale:

`φ(t) - ψ(t) = o(|t| ^ α)` as `t → 0`.

Then `(Sₙ - b n) / n ^ (1 / α)` converges in distribution to `ν`, where `b n` are the centering
constants of `ν`, and the convergence is local: uniformly over the `k` in `n c + dℤ`,

`n ^ (1 / α) / d · P(Sₙ = k) - f((k - b n) / n ^ (1 / α)) → 0`,

where `f` is the density of `ν`. The points `k` outside `n c + dℤ` are not reached by `Sₙ`. The
factor `d` compensates for the mass of `Sₙ` sitting on one integer out of `d`.

This is the general lattice theorem
`TauCeti.Probability.localLimit_lattice_of_tendstoInDistribution` with `a n = n ^ (1 / α)`: near the
origin `|φ(t)| ≤ exp (-s ^ α |t| ^ α / 2)`, so `|φ(t / a n)| ^ n` has the same, integrable, bound
for `|t| ≤ δ a n`. The scale has to be positive: at scale zero the limit is a point mass, which has
no density.

For a symmetric limit, `β = m = 0`, no centering is needed, and the hypothesis on `φ` becomes
`(1 - φ(t)) / |t| ^ α → s ^ α`.

## Main results

* `TauCeti.Probability.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure`: the local limit
  theorem for summands with the first-order behaviour of a stable characteristic function.
* `TauCeti.Probability.localLimit_lattice_of_tendsto_one_sub_charFun_div`: its case of a symmetric
  limit.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §50.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal Topology

namespace TauCeti.Probability

variable {α β m : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The lattice local limit theorem for normal attraction to a stable law.** Let `X 0, X 1, …` be
independent identically distributed integer random variables whose law has maximal span `d` on
`c + dℤ`, and whose characteristic function agrees with that of `ν = stableMeasure α β s m`,
`s > 0`, up to `o(|t| ^ α)` at `0`. Let `b n` be the centering constants of `ν`: the sum of `n ≥ 1`
independent draws from `ν` has the law of `n ^ (1 / α) Y + b n`, for `Y` of law `ν`. Then, uniformly
over the integers `k` in `n c + dℤ`,
`n ^ (1 / α) / d · P(X 0 + ⋯ + X (n - 1) = k) - f((k - b n) / n ^ (1 / α)) → 0`, where `f` is the
density of `ν`. -/
theorem localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) {b : ℕ → ℝ}
    (hb : ∀ n : ℕ, 0 < n → iidSumLaw (stableMeasure α β s m) n =
      (stableMeasure α β s m).map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b n)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s m ((k - b n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hX0 : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    hcast.comp_aemeasurable (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have hφ0 : charFun (P.map fun ω ↦ (X 0 ω : ℝ)) 0 = 1 := by simp
  obtain ⟨hα, hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure hφ0 hφ
  have := isProbabilityMeasure_stableMeasure hα hβ s m
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_norm_le_exp_of_isLittleO_sub_charFun_stableMeasure hs hφ0 hφ)
  simp only [stablePDFReal_def]
  refine localLimit_lattice_of_tendstoInDistribution hindep hident hspan
    ((tendsto_rpow_atTop (inv_pos.2 hα.1)).comp tendsto_natCast_atTop_atTop)
    (fun r hr₀ hr ↦ tendsto_natCast_rpow_mul_pow_of_abs_lt_one α⁻¹
      (abs_lt.2 ⟨by linarith, hr⟩))
    (tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure (X := fun i ω ↦ (X i ω : ℝ))
      (hindep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ hcast) (fun i ↦ (hident i).comp hcast)
      hb hφ)
    (half_pos hδ) (G := fun t ↦ Real.exp (-((s : ℝ) ^ α / 2) * |t| ^ α)) ?_ ?_
  · simpa using (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := 0) hα.1).2
      ⟨by norm_num, half_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hs) α)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn t ht
  have hn' : 0 < (n : ℝ) ^ α⁻¹ := by positivity
  have hv : dist (t / (n : ℝ) ^ α⁻¹) 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact ht.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ) hn')
  refine (pow_le_pow_left₀ (norm_nonneg _) (hball hv) n).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_left_comm,
    Real.mul_abs_div_rpow_inv_rpow (Nat.cast_pos.2 hn) hα.1.ne']

/-- **The lattice local limit theorem for normal attraction to a symmetric stable law.** Let
`X 0, X 1, …` be independent identically distributed integer random variables whose law has maximal
span `d` on `c + dℤ` and characteristic function `φ` with `(1 - φ t) / |t| ^ α → s ^ α` as `t → 0`,
where `s > 0`; this forces `0 < α ≤ 2`. Then, uniformly over the integers `k` in `n c + dℤ`,
`n ^ (1 / α) / d · P(X 0 + ⋯ + X (n - 1) = k) - f(k / n ^ (1 / α)) → 0`, where `f` is the density of
the symmetric stable law with characteristic function `exp (-|s t| ^ α)`. -/
theorem localLimit_lattice_of_tendsto_one_sub_charFun_div {X : ℕ → Ω → ℤ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s)
    (hφ : Tendsto (fun t ↦ (1 - charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t) / (|t| ^ α : ℝ)) (𝓝[≠] 0)
      (𝓝 ((s : ℝ) ^ α : ℝ))) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α 0 s 0 (k / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (measurable_of_countable _).comp_aemeasurable (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have hα := mem_Ioc_of_tendsto_one_sub_charFun_div
    (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hs) α).ne') hφ
  have hb (n : ℕ) (hn : 0 < n) : iidSumLaw (stableMeasure α 0 s 0) n =
      (stableMeasure α 0 s 0).map fun x ↦ (n : ℝ) ^ α⁻¹ * x + 0 := by
    simpa only [add_zero] using iidSumLaw_stableMeasure_zero_skew_zero_location α s hn
  simpa only [sub_zero] using localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure hindep
    hident hspan hs hb (isLittleO_sub_charFun_stableMeasure_of_tendsto hα (by simp) hφ)

end TauCeti.Probability
