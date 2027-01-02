/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.FreePoisson.Basic
public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.FreeProbability.Law.Convergence
public import TauCeti.Probability.FreeProbability.PoissonLimit
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.Probability.Distributions.FreePoisson.Moments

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
and the method of moments, as `TauCeti.Probability.freePoisson` is compactly supported. The moment
convergence holds more generally: if `N ∫ x ^ k dμ_N → κ k` for every `k ≥ 1`, the moments of
`μ_N^{⊞N}` converge to those of a law with free cumulants `κ k`.

## Main results

* `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoisson`: the weak free Poisson
  limit theorem, and
  `TauCeti.IsFreelyIndependentElements.tendsto_law_sum_freePoisson_of_isStarProjection` for
  free projections of trace `r / N`.
* `TauCeti.Probability.tendsto_freeConvPow_freePoisson`: the same limit theorem for the free
  convolution powers `μ_N^{⊞N}` of laws with the Bernoulli moments `r / N * c ^ k`, and
  `TauCeti.Probability.tendsto_integral_pow_freeConvPow_freePoisson`: the convergence of
  their moments.
* `TauCeti.Probability.tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul`: the moments of
  `μ_N^{⊞N}` converge to `∑_{π ∈ NC(n)} ∏_{B ∈ π} κ #B` whenever `N ∫ x ^ k dμ_N → κ k` for
  `k ≥ 1`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Proposition 12.11 and
  Lecture 12, and Theorem 13.1 for the limit theorem for sums of free, identically distributed
  elements.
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
theorem tendsto_law_sum_freePoisson
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 →
      φ N (b N j ^ k) = ((r : ℝ) : ℂ) / N * (c : ℂ) ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoisson r c).toProbabilityMeasure) := by
  refine PositiveLinearMap.tendsto_law_of_tendsto_apply_pow φ hφ (fun N => ∑ j, b N j)
    (fun N => isSelfAdjoint_sum _ fun j _ => hb N j)
    (Probability.isCompact_support_freePoisson r c) Measure.measure_compl_support
    fun n => ?_
  have := tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow (φ := fun N => (φ N).toLinearMap) h
    (Eventually.of_forall hφ) hmom n
  simpa [Probability.integral_pow_freePoisson] using this

/-- **The weak free Poisson limit theorem for projections.** Let `φ N` be states and `b N j`
selfadjoint. If, for all large `N`, the elements `b N 0, …, b N (N - 1)` are free projections of
trace `r / N`, then the laws of their sums converge weakly to the free Poisson law `π_{r,1}` of
rate `r`. Such projections exist only once `N ≥ r`. -/
theorem tendsto_law_sum_freePoisson_of_isStarProjection
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N).toLinearMap (b N))
    (hφ : ∀ N, φ N 1 = 1) (hb : ∀ N j, IsSelfAdjoint (b N j)) {r : ℝ≥0}
    (hp : ∀ᶠ N in atTop, ∀ j, IsStarProjection (b N j) ∧ φ N (b N j) = ((r : ℝ) : ℂ) / N) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N =>
      ⟨(φ N).law (∑ j, b N j),
        (φ N).isProbabilityMeasure_law (hφ N) (isSelfAdjoint_sum _ fun j _ => hb N j)⟩) atTop
      (𝓝 (Probability.freePoisson r 1).toProbabilityMeasure) := by
  refine tendsto_law_sum_freePoisson h hφ hb ?_
  filter_upwards [hp] with N hN j k hk
  rw [(hN j).1.isIdempotentElem.pow_eq hk, (hN j).2]
  simp

end TauCeti.IsFreelyIndependentElements

namespace TauCeti.Probability

/-- **Moment convergence for free convolution powers.** Let `μ N` be compactly supported
probability measures whose rescaled moments converge, `N * ∫ x ^ k dμ_N → κ k` for every `k ≥ 1`.
Then every moment of the free convolution power `μ_N^{⊞N}` converges to
`∑_{π ∈ NC(n)} ∏_{B ∈ π} κ #B`, the moment of a law whose free cumulants are the `κ k`. -/
theorem tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul {μ : ℕ → Measure ℝ}
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, IsCompact (μ N).support) {κ : ℕ → ℝ}
    (hκ : ∀ k, k ≠ 0 → Tendsto (fun N : ℕ => (N : ℝ) * ∫ x, x ^ k ∂μ N) atTop (𝓝 (κ k)))
    (n : ℕ) :
    Tendsto (fun N => ∫ x, x ^ n ∂(μ N).freeConvPow N) atTop
      (𝓝 (∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, κ #B)) := by
  -- Realize `μ_N^{⊞N}` as the law of a sum of `N` free copies of `μ N`.
  choose A _ _ _ φ b hφ hb hfree hlaw _ using fun N =>
    exists_isFreelyIndependentElements_law_eq (fun _ : Fin N => μ N) fun _ => hμ N
  have hsum (N : ℕ) : (φ N).law (∑ j, b N j) = (μ N).freeConvPow N := by
    simpa using (hfree N).law_sum (hφ N) (T := univ) (fun j _ => hb N j) fun j _ => hlaw N j
  have h := tendsto_apply_sum_pow_of_tendsto_natCast_mul (φ := fun N => (φ N).toLinearMap)
    (Eventually.of_forall hfree) (Eventually.of_forall hφ)
    (m := fun N k => ((∫ x, x ^ k ∂μ N : ℝ) : ℂ)) (κ := fun k => (κ k : ℂ)) ?_
    (fun k hk => by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (hκ k hk)) n
  · have hre := (Complex.continuous_re.tendsto _).comp h
    simp_rw [← hsum]
    convert hre using 2 with N
    · rw [Function.comp_apply, PositiveLinearMap.coe_toLinearMap,
        ← PositiveLinearMap.ofReal_integral_pow_law _ (isSelfAdjoint_sum _ fun j _ => hb N j),
        Complex.ofReal_re]
    · norm_cast
  · refine .of_forall fun N j k _ => ?_
    rw [PositiveLinearMap.coe_toLinearMap,
      ← PositiveLinearMap.ofReal_integral_pow_law _ (hb N j), hlaw N j]

/-- **Moment convergence in the free Poisson limit theorem for free convolution powers.** Let
`μ N` be compactly supported probability measures with, for all large `N`, the Bernoulli moments
`∫ x ^ k dμ_N = r / N * c ^ k` for `k ≥ 1`. Then every moment of the free convolution power
`μ_N^{⊞N}` converges to the corresponding moment of the free Poisson law `π_{r,c}`. -/
theorem tendsto_integral_pow_freeConvPow_freePoisson {μ : ℕ → Measure ℝ}
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, IsCompact (μ N).support) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ k, k ≠ 0 → ∫ x, x ^ k ∂μ N = r / N * c ^ k) (n : ℕ) :
    Tendsto (fun N => ∫ x, x ^ n ∂(μ N).freeConvPow N) atTop
      (𝓝 (∫ x, x ^ n ∂freePoisson r c)) := by
  have h := tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul hμ
    (κ := fun k => r * c ^ k) (fun k hk => tendsto_const_nhds.congr' ?_) n
  · rwa [NoncrossingPartition.sum_prod_mul_pow_card, card_univ, Fintype.card_fin,
      ← integral_pow_freePoisson] at h
  · filter_upwards [hmom, eventually_ne_atTop 0] with N hN hN0
    rw [hN k hk]
    field_simp [Nat.cast_ne_zero.2 hN0]

/-- **The free Poisson limit theorem for free convolution powers.** Let `μ N` be compactly
supported probability measures with, for all large `N`, the Bernoulli moments
`∫ x ^ k dμ_N = r / N * c ^ k` for `k ≥ 1`, as for `(1 - r / N) δ₀ + (r / N) δ_c` once `N ≥ r`.
Then the free convolution powers `μ_N^{⊞N}` converge weakly to the free Poisson law `π_{r,c}`. -/
theorem tendsto_freeConvPow_freePoisson {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    (hμ : ∀ N, IsCompact (μ N).support) {r : ℝ≥0} {c : ℝ}
    (hmom : ∀ᶠ N in atTop, ∀ k, k ≠ 0 → ∫ x, x ^ k ∂μ N = r / N * c ^ k) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N => ⟨(μ N).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow (hμ N) N⟩) atTop
      (𝓝 (freePoisson r c).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    (isCompact_support_freePoisson r c) Measure.measure_compl_support
    (fun n => .of_forall fun N =>
      have := Measure.isProbabilityMeasure_freeConvPow (hμ N) N
      integrable_of_continuousOn_of_measure_compl_eq_zero
        (Measure.isCompact_support_freeConvPow _ _) Measure.measure_compl_support (by fun_prop))
    fun n => tendsto_integral_pow_freeConvPow_freePoisson hμ hmom n

end TauCeti.Probability
