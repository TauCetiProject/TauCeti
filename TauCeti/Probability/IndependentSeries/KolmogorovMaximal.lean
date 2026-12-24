/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.Process.Filtration.Draw
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Kolmogorov's maximal inequality

For independent square-integrable centred real random variables `X i` with partial sums `S k`, the
probability that some `|S k|`, `k ≤ n`, is at least `a > 0` is at most
`(∑ i < n, Var (X i)) / a ^ 2`
(`ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_partialSum_le`). This is Chebyshev's
inequality for `S n`, with the running maximum of `|S k|` in place of `|S n|`.

The partial sums form a martingale, so their squares form a submartingale, to which Doob's maximal
inequality applies.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Theorem 2.5.5, p. 91.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open TauCeti.Probability (partialSum partialSum_apply ae_forall_le_partialSum_eq memLp_partialSum
  drawFiltration drawFiltration_eq_comap measurable_drawFiltration)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The partial sums `S k` of independent, measurable, integrable, centred random variables `X i`
form a martingale, for the filtration `σ(X 0, …, X (k - 1))`. -/
theorem martingale_partialSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Ω → E} (hind : iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, Integrable (X i) μ) (hmean : ∀ i, μ[X i] = 0) :
    Martingale (partialSum X) (drawFiltration X hXm) μ := by
  have := hind.isProbabilityMeasure
  have hX' (i : ℕ) : Measurable[drawFiltration X hXm (i + 1)] (X i) :=
    measurable_drawFiltration hXm i.lt_succ_self
  rw [show partialSum X = fun k ω ↦ ∑ i ∈ range k, X i ω from
    funext fun k ↦ funext (partialSum_apply X k)]
  refine TauCeti.MeasureTheory.martingale_sum_range (fun i ↦ (hX' i).stronglyMeasurable) hX
    fun i ↦ ?_
  have hindep : Indep (.comap (X i) inferInstance) (drawFiltration X hXm i) μ := by
    rw [drawFiltration_eq_comap]
    exact (hind.indepFun_prefix hXm i).symm
  exact (condExp_indep_eq (hXm i).comap_le ((drawFiltration X hXm).le i)
    (comap_measurable (X i)).stronglyMeasurable hindep).trans (.of_eq (funext fun _ ↦ hmean i))

/-- Kolmogorov's maximal inequality for measurable random variables. -/
private theorem measureReal_exists_le_abs_partialSum_le_of_measurable {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} ≤ (∑ i ∈ range n, Var[X i; μ]) / a ^ 2 := by
  have := hind.isProbabilityMeasure
  have hSL (k : ℕ) : MemLp (partialSum X k) 2 μ := memLp_partialSum fun i _ ↦ hX i
  have hM := hind.martingale_partialSum hXm (fun i ↦ (hX i).integrable one_le_two) hmean
  have hsub : Submartingale (fun k ω ↦ partialSum X k ω ^ 2) (drawFiltration X hXm) μ := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hM.norm_rpow one_le_two fun k ↦ by
        simpa only [Real.rpow_two] using (hSL k).integrable_norm_pow two_ne_zero
  have hmean0 : μ[partialSum X n] = 0 := by
    simp only [partialSum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two]
    exact sum_eq_zero fun i _ ↦ hmean i
  have hvar : ∫ ω, partialSum X n ω ^ 2 ∂μ = ∑ i ∈ range n, Var[X i; μ] := by
    rw [← variance_of_integral_eq_zero (hSL n).aestronglyMeasurable.aemeasurable hmean0,
      ← IndepFun.variance_sum (fun i _ ↦ hX i) fun i _ j _ hij ↦ hind.indepFun hij]
    congr 1
    ext ω
    simp [partialSum_apply]
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (c : ℝ) = a ^ 2 := ⟨⟨a ^ 2, sq_nonneg a⟩, rfl⟩
  have hE : {ω | ∃ k ∈ range (n + 1), (c : ℝ) ≤ partialSum X k ω ^ 2} =
      {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} := by
    ext ω
    simp only [hc, mem_range, Order.lt_add_one_iff, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [← sq_abs (partialSum X k ω), pow_le_pow_iff_left₀ ha.le (abs_nonneg _) two_ne_zero]
  have h := hsub.mul_measure_exists_mem_le_le (fun k ω ↦ sq_nonneg _) c (F := range (n + 1))
    (T := n) fun k hk ↦ Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [hE] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ sq_nonneg _),
    ENNReal.coe_toReal, hc] at h'
  rw [le_div_iff₀' (by positivity)]
  exact h'.trans_eq hvar

/-- **Kolmogorov's maximal inequality.** Let `X i`, `i < n`, be independent square-integrable
random variables of mean `0`, with partial sums `S k`. For `a > 0`, the probability that some
`|S k|`, `k ≤ n`, is at least `a` is at most `(∑ i < n, Var (X i)) / a ^ 2`. -/
theorem measureReal_exists_le_abs_partialSum_le {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {n : ℕ}
    (hX : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} ≤ (∑ i ∈ range n, Var[X i; μ]) / a ^ 2 := by
  -- Replace the variables by a measurable independent family, vanishing from `n` on.
  obtain ⟨Y, hYm, hXY, hY0, hindY⟩ := hind.exists_measurable_ae_eq (s := {i | i < n})
    (fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable) 0
  have hset : μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} =
      μ.real {ω | ∃ k ≤ n, a ≤ |partialSum Y k ω|} :=
    measureReal_congr <| Filter.Eventually.set_eq <|
      (ae_forall_le_partialSum_eq (n := n) hXY).mono fun ω hω ↦
        exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k hk]
  rw [hset, sum_congr rfl fun i hi ↦ variance_congr (hXY i (mem_range.1 hi))]
  refine hindY.measureReal_exists_le_abs_partialSum_le_of_measurable hYm (fun i ↦ ?_) (fun i ↦ ?_)
    n ha
  · by_cases hi : i < n
    · exact (memLp_congr_ae (hXY i hi)).1 (hX i hi)
    · rw [hY0 i hi]
      have := hind.isProbabilityMeasure
      exact memLp_const 0
  · by_cases hi : i < n
    · rw [← integral_congr_ae (hXY i hi), hmean i hi]
    · simp [hY0 i hi]

end ProbabilityTheory.iIndepFun
