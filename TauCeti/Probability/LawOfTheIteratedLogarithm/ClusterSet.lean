/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecificLimits.QuotientIncrements
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.LawOfTheIteratedLogarithm.LowerHalf
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Instances.Real.ClusterPt

/-!
# The cluster set of normalised sums of identically distributed variables

Let `X 0, X 1, …` be real random variables with a common law with finite `p`-th moment, and let
`S n = ∑ i < n, X i` be their partial sums. For a normalising sequence `a` with `n ≤ |a n| ^ p`
eventually and `a n / a (n + 1) → 1`, such as `a n = √(2 n log log n)` with `p = 2` in the law of
the iterated logarithm, the normalised sums `S n / a n` move by vanishing steps along almost every
path on which they stay bounded: `X n / a (n + 1) → 0` almost surely by the first Borel–Cantelli
lemma, since `∑ n P(|X 0| ^ p > ε ^ p n)` is finite when `E[|X 0| ^ p]` is. Their set of cluster
points is then the whole interval between their lower and upper limits.

No independence is assumed for this. By the Hartman–Wintner law
(`TauCeti.Probability.hartman_wintner`), for independent, identically distributed summands with mean
`0` and variance `σ²` the lower and upper limits of `S n / √(2 n log log n)` are almost surely `-σ`
and `σ`, so the cluster set of this sequence is almost surely `[-σ, σ]`.

## Main results

* `TauCeti.Probability.ae_mapClusterPt_sum_div_iff_of_identDistrib`: almost surely, if the lower
  and upper limits of `S n / a n` in `EReal` are finite, then `c` is a cluster point of `S n / a n`
  if and only if it lies between them.
* `TauCeti.Probability.hartman_wintner_clusterPt`: for independent identically distributed summands
  with mean `0` and variance `σ²`, almost surely the cluster points of `S n / √(2 n log log n)` are
  exactly the points of `[-σ, σ]`.

## References

* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* Rick Durrett, *Probability: Theory and Examples*, 5th ed., Exercise 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}

/-- **The cluster set of normalised sums is an interval.** Let `X i` be real random variables with
a common law (on another space) with finite `p`-th moment, and let `a` be a normalising sequence
with `n ≤ |a n| ^ p` eventually and `a n / a (n + 1) → 1`. Then almost surely, whenever the lower
and upper limits of `S n / a n`, taken in `EReal`, are finite, where `S n = ∑ i < n, X i`, a real
number `c` is a cluster point of `S n / a n` if and only if it lies between these limits. The
variables need not be independent; the law of the iterated logarithm uses the case `p = 2`. -/
theorem ae_mapClusterPt_sum_div_iff_of_identDistrib (hX : ∀ i, IdentDistrib (X i) Y P Q)
    {p : ℝ≥0} (hY : MemLp Y p Q) {a : ℕ → ℝ} (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ |a n| ^ (p : ℝ))
    (hratio : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≠ ⊤ →
      liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≠ ⊥ →
      ∀ c : ℝ, MapClusterPt c atTop (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / a n) ↔
        liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop ≤ c ∧
          (c : EReal) ≤
            limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) / a n : ℝ) : EReal)) atTop := by
  filter_upwards [ae_tendsto_div_add_one_of_identDistrib hX hY ha] with ω hω
  intro hsup hinf c
  have hS : Tendsto (fun n ↦ ((∑ i ∈ Finset.range (n + 1), X i ω) -
      ∑ i ∈ Finset.range n, X i ω) / a (n + 1)) atTop (𝓝 0) := by
    simpa only [Finset.sum_range_succ, add_sub_cancel_left] using hω
  exact mapClusterPt_atTop_iff_of_tendsto_sub
    (tendsto_div_add_one_sub_div (S := fun n ↦ ∑ i ∈ Finset.range n, X i ω) hS hratio
      (EReal.isBoundedUnder_abs_of_limsup_ne_top_of_liminf_ne_bot hsup hinf))

/-- **The cluster set in the Hartman–Wintner law of the iterated logarithm** (Durrett, Exercise
8.5.2). Let `X 0, X 1, …` be independent and identically distributed with `E[X 0] = 0` and
`E[X 0 ^ 2] = σ ^ 2 < ∞`. Then almost surely a real number `c` is a cluster point of
`(∑ k < n, X k) / √(2 * n * log (log n))` if and only if `-σ ≤ c ≤ σ`. -/
theorem hartman_wintner_clusterPt (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ,
      MapClusterPt c atTop
          (fun n : ℕ ↦ (∑ k ∈ Finset.range n, X k ω) / √(2 * n * Real.log (Real.log n))) ↔
        c ∈ Set.Icc (-√(∫ ω, X 0 ω ^ 2 ∂P)) √(∫ ω, X 0 ω ^ 2 ∂P) := by
  -- Once `log (log n) ≥ 1`, the scale satisfies `n ≤ √(2 * n * log (log n)) ^ 2`.
  have ha : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ≤ |√(2 * n * Real.log (Real.log n))| ^ ((2 : ℝ≥0) : ℝ) := by
    filter_upwards [((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply] at hn
    rw [abs_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_ofNat, Real.rpow_two,
      Real.sq_sqrt (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  filter_upwards [hartman_wintner hident hX hmean hindep,
    ae_mapClusterPt_sum_div_iff_of_identDistrib hident (p := 2) (by exact_mod_cast hX) ha
      (by simpa only [TauCeti.iteratedLogScale_def] using
        TauCeti.tendsto_iteratedLogScale_div_iteratedLogScale_add_one)] with ω ⟨hsup, hinf⟩ hω c
  rw [← EReal.coe_neg] at hinf
  rw [hω (hsup ▸ EReal.coe_ne_top _) (hinf ▸ EReal.coe_ne_bot _) c, hsup, hinf,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, Set.mem_Icc]

end TauCeti.Probability
