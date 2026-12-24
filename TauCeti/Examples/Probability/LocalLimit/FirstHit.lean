/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.FirstHit
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# First passage times of the simple random walk

The steps of the simple random walk have mean `0`, variance `1` and maximal span `2` on `1 + 2ℤ`,
so `τₖ`, the first time at which the walk started at `k` is at `0`, obeys the local limit theorem
with `g` the density of `N(0, 1)`, over the `k` with the parity of `n`:
`|(√n / 2) · n · P(τₖ = n) - k · g(-k / √n)| ≤ ε k`.

The first example states this theorem, and the limit `n ^ (3 / 2) · P(τₖ = n) → 2 k / √(2π)` for
fixed `k` along the `n` with the parity of `k`. The second is the numerical error at `n = 100`,
`k = 10`. The third is the degenerate case `k = 0`, where `{τₖ = n}` is empty for `n ≥ 1`, and the
last shows that the estimate is false without the parity condition.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Finset
open scoped Topology

namespace TauCeti.Examples.LocalLimitFirstHit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- For the simple random walk, uniformly over the `k` with the parity of `n`,
`|(√n / 2) · n · P(τₖ = n) - k · g(-k / √n)| ≤ ε k`, where `g` is the density of `N(0, 1)`. For
fixed `k`, `n ^ (3 / 2) · P(τₖ = n) → 2 k / √(2π)` along the `n` with `k + n` even. -/
example (h : IsSimpleRandomWalk P ξ) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ∣ (k : ℤ) + n →
      |√(n : ℝ) / 2 * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} -
        k * gaussianPDFReal 0 1 (-k / √(n : ℝ))| ≤ ε * k) ∧
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0})
      (atTop ⊓ 𝓟 {n | 2 ∣ (k : ℤ) + n}) (𝓝 (2 * k / √(2 * Real.pi))) := by
  have hspan : (P.map (ξ 0)).HasMaximalSpan 1 2 := (h.hasLaw 0).map_eq ▸ hasMaximalSpan_signLaw
  have hlaw := (h.hasLaw 0).intCast_of_signLaw
  have hmean := hlaw.integral_rademacherMeasure
  have hvar := hlaw.variance_rademacherMeasure
  refine ⟨?_, fun k ↦ ?_⟩
  · simpa [hmean, hvar] using h.indep.localLimit_firstHit_gaussianPDFReal (h.identDistrib · 0)
      (h.ae_neg_one_le 0) hspan
  · simpa [hvar, gaussianPDFReal_zero_one, div_eq_mul_inv] using
      h.indep.tendsto_mul_sqrt_mul_measureReal_firstHit (h.identDistrib · 0) (h.ae_neg_one_le 0)
        hspan hmean k

/-- At `n = 100` and `k = 10` the error in the local limit theorem is at most `k / 2000`: the two
terms are `50 · P(S₁₀₀ = -10) = 2.4237…` and `10 · g(-1) = 2.4197…`. -/
example (h : IsSimpleRandomWalk P ξ) :
    |√(100 : ℝ) / 2 * 100 * P.real {ω | (∀ s < 100, 0 < 10 + ∑ i ∈ range s, ξ i ω) ∧
        10 + ∑ i ∈ range 100, ξ i ω = 0} -
      10 * gaussianPDFReal 0 1 (-10 / √(100 : ℝ))| ≤ 1 / 2000 * 10 := by
  have hhit := h.indep.natCast_mul_measureReal_firstHit_eq
    (h.identDistrib · 0) (h.ae_neg_one_le 0) 10 100
  have hend : P.real {ω | ∑ i ∈ range 100, ξ i ω = -10} = (Nat.choose 100 55 : ℝ) / 2 ^ 100 := by
    have hp := congrArg ENNReal.toReal (h.measure_partialSum_eq_sub_two_mul 100 55)
    have hx : ((100 : ℕ) : ℤ) - 2 * (55 : ℕ) = -10 := by norm_num
    rw [hx] at hp
    simpa only [measureReal_def, partialSum_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat] using hp
  have hsqrt : √(100 : ℝ) = 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hz : gaussianPDFReal 0 1 (-10 / √(100 : ℝ)) ∈ Set.Ioo 0.24197072 0.24197074 := by
    rw [hsqrt, neg_div, div_self (by norm_num), gaussianPDFReal_zero_neg]
    exact gaussianPDFReal_zero_one_one_mem_Ioo
  set z := gaussianPDFReal 0 1 (-10 / √(100 : ℝ))
  push_cast at hhit
  rw [hend] at hhit
  rw [hsqrt, mul_assoc, hhit]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  rw [abs_le]
  constructor <;> linarith [hz.1, hz.2]

/-- For `k = 0` and `n ≥ 1` the event `{τₖ = n}` is empty, since the walk starts at `0`. -/
example {n : ℕ} (hn : 0 < n) :
    {ω | (∀ s < n, 0 < ((0 : ℕ) : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
      ((0 : ℕ) : ℤ) + ∑ i ∈ range n, ξ i ω = 0} = ∅ :=
  Set.eq_empty_of_forall_notMem fun ω hω ↦ by simpa using hω.1 0 hn

/-- The parity condition is needed: `P(τ₁ = n) = 0` for even `n`, while `g(-1 / √n)` tends to
`g(0) > 0`. -/
example (h : IsSimpleRandomWalk P ξ) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |√(n : ℝ) / 2 * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} -
        k * gaussianPDFReal 0 1 (-k / √(n : ℝ))| ≤ ε * k := by
  intro H
  have hg : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hlim : Tendsto (fun n : ℕ ↦ gaussianPDFReal 0 1 (-1 / √(n : ℝ))) atTop
      (𝓝 (gaussianPDFReal 0 1 0)) :=
    ((contDiff_gaussianPDFReal 0 1 (n := 0)).continuous.tendsto 0).comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (-1))
  obtain ⟨n, ⟨hn, hgn⟩, hpar⟩ := (((H _ (half_pos hg)).and
    (hlim.eventually_const_lt (half_lt_self hg))).and_frequently
      (frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, even_two_mul N⟩)).exists
  have hodd : ¬ Even ((n : ℤ) + -1) := by
    rw [Int.even_add]
    simpa using hpar
  have hzero : P.real {ω | ∑ i ∈ range n, ξ i ω = -1} = 0 := by
    have := h.measure_partialSum_eq n (-1)
    rw [ite_eq_right fun hc ↦ hodd hc.2] at this
    simpa only [measureReal_def, partialSum_apply, ENNReal.toReal_zero] using
      congrArg ENNReal.toReal this
  have hhit := h.indep.natCast_mul_measureReal_firstHit_eq
    (h.identDistrib · 0) (h.ae_neg_one_le 0) 1 n
  have h1 := hn 1
  rw [mul_assoc, hhit] at h1
  simp only [Nat.cast_one, hzero, mul_zero, one_mul, zero_sub, abs_neg, mul_one] at h1
  exact absurd ((le_abs_self _).trans h1) (not_le.2 hgn)

end TauCeti.Examples.LocalLimitFirstHit
