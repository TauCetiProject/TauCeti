/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson
public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.FreeProbability.Law.Convergence
public import TauCeti.Probability.FreeProbability.PoissonLimit

/-!
# Weak convergence in the free Poisson limit theorem

The free Poisson limit theorem identifies the weak limit of the laws of sums of `N` free
selfadjoint elements with the Bernoulli moments `r / N * c ^ k` as the free Poisson law `π_{r,c}`:
in particular, sums of `N` free projections of trace `r / N` have laws converging weakly to
`π_{r,1}`. Such projections exist in a state only once `N ≥ r`, so the hypotheses are required only
for all large `N`. Realizing `N` free copies of a law `μ_N` turns this into the measure-level
statement that `μ_N^{⊞N}` converges weakly to `π_{r,c}` when `μ_N` has the moments
`r / N * c ^ k` for `k ≥ 1`.

These are weak-convergence consequences of the algebraic moment-level free Poisson limit theorem
and the method of moments, as `TauCeti.Probability.freePoissonReal` is compactly supported.

## Main results

* `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal`: the weak free Poisson
  limit theorem, and
  `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal_of_isStarProjection` for
  free projections of trace `r / N`.
* `TauCeti.Probability.tendsto_freeConvPow_freePoissonReal`: the same limit theorem for the free
  convolution powers `μ_N^{⊞N}` of laws with the Bernoulli moments `r / N * c ^ k`, and
  `TauCeti.Probability.tendsto_integral_pow_freeConvPow_freePoissonReal`: the convergence of
  their moments.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Proposition 12.11 and
  Lecture 12.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, §5.3.3.
-/

public section

open MeasureTheory Filter Topology Finset
open scoped NNReal ComplexOrder

namespace TauCeti.IsFreelyIndependentElements

variable {A : ℕ → Type*} [∀ N, CStarAlgebra (A N)] [∀ N, PartialOrder (A N)]
  [∀ N, StarOrderedRing (A N)] {φ : ∀ N, A N →ₚ[ℂ] ℂ} {b : ∀ N, Fin N → A N}

/-- **The weak free Poisson limit theorem.** Let `φ N` be states and `b N j` selfadjoint, and
suppose that, for all large `N`, the elements `b N 0, …, b N (N - 1)` are free with the Bernoulli
moments `φ N (b N j ^ k) = r / N * c ^ k` for `k ≥ 1`. Then the laws of the row sums converge
weakly to the free Poisson law `π_{r,c}`. -/
theorem tendsto_law_sum_freePoissonReal
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 →
      φ N (b N j ^ k) = ((r : ℝ) : ℂ) / N * (c : ℂ) ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoissonReal r c).toProbabilityMeasure) := by
  refine PositiveLinearMap.tendsto_law_of_tendsto_apply_pow φ hφ (fun N => ∑ j, b N j)
    (fun N => isSelfAdjoint_sum _ fun j _ => hb N j)
    (Probability.isCompact_support_freePoissonReal r c) Measure.measure_compl_support
    fun n => ?_
  have := tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow (φ := fun N => (φ N).toLinearMap) h
    (Eventually.of_forall hφ) hmom n
  simpa [Probability.integral_pow_freePoissonReal] using this

/-- **The weak free Poisson limit theorem for projections.** Let `φ N` be states and `b N j`
selfadjoint. If, for all large `N`, the elements `b N 0, …, b N (N - 1)` are free projections of
trace `r / N`, then the laws of their sums converge weakly to the free Poisson law `π_{r,1}` of
rate `r`. Such projections exist only once `N ≥ r`. -/
theorem tendsto_law_sum_freePoissonReal_of_isStarProjection
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0}
    (hp : ∀ᶠ N in atTop, ∀ j, IsStarProjection (b N j) ∧ φ N (b N j) = ((r : ℝ) : ℂ) / N) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoissonReal r 1).toProbabilityMeasure) := by
  refine tendsto_law_sum_freePoissonReal h hφ hb ?_
  filter_upwards [hp] with N hN j k hk
  rw [(hN j).1.isIdempotentElem.pow_eq hk, (hN j).2]
  simp

end TauCeti.IsFreelyIndependentElements

namespace TauCeti.Probability

/-- **The free Poisson limit theorem for free convolution powers.** Let `μ N` be compactly
supported probability measures with, for all large `N`, the Bernoulli moments
`∫ x ^ k dμ_N = r / N * c ^ k` for `k ≥ 1`, as for `(1 - r / N) δ₀ + (r / N) δ_c` once `N ≥ r`.
Then the free convolution powers `μ_N^{⊞N}` converge weakly to the free Poisson law `π_{r,c}`. -/
theorem tendsto_freeConvPow_freePoissonReal {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : ∀ N, IsCompact (μ N).support) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ k, k ≠ 0 → ∫ x, x ^ k ∂μ N = r / N * c ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N => ⟨(μ N).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow (hμ N) N⟩) atTop
      (𝓝 (freePoissonReal r c).toProbabilityMeasure) := by
  -- Realize `μ_N^{⊞N}` as the law of a sum of `N` free copies of `μ N`.
  choose A _ _ _ φ b hφ hb hfree hlaw _ using fun N =>
    exists_isFreelyIndependentElements_law_eq (fun _ : Fin N => μ N) fun _ => hμ N
  refine (IsFreelyIndependentElements.tendsto_law_sum_freePoissonReal
    (Eventually.of_forall hfree) hφ hb ?_).congr fun N => Subtype.ext ?_
  · filter_upwards [hmom] with N hN j k hk
    rw [← PositiveLinearMap.ofReal_integral_pow_law _ (hb N j), hlaw N j, hN k hk]
    simp
  · simpa using (hfree N).law_sum (hφ N) (T := univ) (fun j _ => hb N j) fun j _ => hlaw N j

/-- **Moment convergence in the free Poisson limit theorem for free convolution powers.** Let
`μ N` be compactly supported probability measures with, for all large `N`, the Bernoulli moments
`∫ x ^ k dμ_N = r / N * c ^ k` for `k ≥ 1`. Then every moment of the free convolution power
`μ_N^{⊞N}` converges to the corresponding moment of the free Poisson law `π_{r,c}`. -/
theorem tendsto_integral_pow_freeConvPow_freePoissonReal {μ : ℕ → Measure ℝ}
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, IsCompact (μ N).support) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ k, k ≠ 0 → ∫ x, x ^ k ∂μ N = r / N * c ^ k) (n : ℕ) :
    Tendsto (fun N => ∫ x, x ^ n ∂(μ N).freeConvPow N) atTop
      (𝓝 (∫ x, x ^ n ∂freePoissonReal r c)) := by
  -- Realize `μ_N^{⊞N}` as the law of a sum of `N` free copies of `μ N`.
  choose A _ _ _ φ b hφ hb hfree hlaw _ using fun N =>
    exists_isFreelyIndependentElements_law_eq (fun _ : Fin N => μ N) fun _ => hμ N
  have hsum (N : ℕ) : (φ N).law (∑ j, b N j) = (μ N).freeConvPow N := by
    simpa using (hfree N).law_sum (hφ N) (T := univ) (fun j _ => hb N j) fun j _ => hlaw N j
  have h := tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow (φ := fun N => (φ N).toLinearMap)
    (Eventually.of_forall hfree) (Eventually.of_forall hφ) (r := ((r : ℝ) : ℂ)) (c := (c : ℂ))
    ?_ n
  · have hre := (Complex.continuous_re.tendsto _).comp h
    simp_rw [← hsum]
    convert hre using 2 with N
    · rw [Function.comp_apply, PositiveLinearMap.coe_toLinearMap,
        ← PositiveLinearMap.ofReal_integral_pow_law _ (isSelfAdjoint_sum _ fun j _ => hb N j),
        Complex.ofReal_re]
    · rw [integral_pow_freePoissonReal]
      norm_cast
  · filter_upwards [hmom] with N hN j k hk
    rw [PositiveLinearMap.coe_toLinearMap,
      ← PositiveLinearMap.ofReal_integral_pow_law _ (hb N j), hlaw N j, hN k hk]
    simp

end TauCeti.Probability
