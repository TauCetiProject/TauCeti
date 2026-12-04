/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecificLimits.QuotientIncrements
import TauCeti.Probability.IdentDistrib
import TauCeti.Topology.Instances.Real.ClusterPt

/-!
# The cluster set of normalised sums of identically distributed variables

Let `X 0, X 1, …` be real random variables with a common square-integrable law, and let
`S n = ∑ i < n, X i` be their partial sums. For a normalising sequence `a` with `n ≤ a n ^ 2`
eventually and `a n / a (n + 1) → 1`, such as `a n = √(2 n log log n)` in the law of the iterated
logarithm, the normalised sums `S n / a n` move by vanishing steps along almost every path on which
they stay bounded: `X n / a (n + 1) → 0` almost surely by the first Borel–Cantelli lemma, since
`∑ n P(X 0 ^ 2 > ε² n)` is finite when `E[X 0 ^ 2]` is. Their set of cluster points is then the
whole interval between their lower and upper limits.

In the law of the iterated logarithm for independent, identically distributed summands with mean
`0` and variance `σ²`, the lower and upper limits of `S n / √(2 n log log n)` are `-σ` and `σ`, and
the theorem here turns this into the statement that the cluster set is `[-σ, σ]`. No independence
is assumed here.

## Main results

* `TauCeti.Probability.ae_mapClusterPt_sum_div_iff_of_identDistrib`: almost surely, if the lower
  and upper limits of `S n / a n` in `EReal` are finite, then `c` is a cluster point of `S n / a n`
  if and only if it lies between them.

## References

* Rick Durrett, *Probability: Theory and Examples*, 5th ed., Exercise 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace TauCeti.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}

/-- For real variables with a common square-integrable law and a normalising sequence `a` with
`n ≤ a n ^ 2` eventually, almost surely `X n / a (n + 1)` tends to `0`. -/
private theorem ae_tendsto_div_add_one_of_identDistrib (hX : ∀ i, IdentDistrib (X i) Y P Q)
    (hY : MemLp Y 2 Q) {a : ℕ → ℝ} (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ a n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω / a (n + 1)) atTop (𝓝 0) := by
  have ha' : ∀ᶠ n in atTop, ((n + 1 : ℕ) : ℝ) ≤ |a (n + 1)| ^ (((2 : ℝ≥0)) : ℝ) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually ha] with n hn
    simpa [sq_abs] using hn
  have hs : Tendsto (fun n ↦ |a (n + 1)|) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    filter_upwards [ha'] with n hn
    rw [Function.comp_apply, Function.comp_apply, ← Real.sqrt_sq (abs_nonneg (a (n + 1)))]
    exact Real.sqrt_le_sqrt (by simpa using hn)
  filter_upwards [ae_eventually_forall_lt_norm_le_mul_of_identDistrib hX (p := 2)
    (by simpa using hY) hs ha'] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hω (ε / 2) (by positivity)] with n hn
  have hXn := hn n (Nat.lt_succ_self n)
  rw [Real.norm_eq_abs] at hXn
  rw [Real.dist_eq, sub_zero, abs_div]
  rcases eq_or_ne (a (n + 1)) 0 with h0 | h0
  · simp [h0, hε]
  rw [div_lt_iff₀ (abs_pos.2 h0)]
  exact hXn.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.2 h0))

/-- **The cluster set of normalised sums is an interval.** Let `X i` be real random variables with
a common square-integrable law (on another space), and let `a` be a normalising sequence with
`n ≤ a n ^ 2` eventually and `a n / a (n + 1) → 1`. Then almost surely, whenever the lower and upper
limits of `S n / a n`, taken in `EReal`, are finite, where `S n = ∑ i < n, X i`, a real number `c`
is a cluster point of `S n / a n` if and only if it lies between these limits. The variables need
not be independent. -/
theorem ae_mapClusterPt_sum_div_iff_of_identDistrib (hX : ∀ i, IdentDistrib (X i) Y P Q)
    (hY : MemLp Y 2 Q) {a : ℕ → ℝ} (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ a n ^ 2)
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
  -- Finite lower and upper limits bound the normalised sums eventually.
  have hb : IsBoundedUnder (· ≤ ·) atTop fun n ↦ |(∑ i ∈ Finset.range n, X i ω) / a n| := by
    obtain ⟨x, hx, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hsup)
    obtain ⟨y, -, hy⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 hinf)
    refine isBoundedUnder_of_eventually_le (a := max |x| |y|) ?_
    filter_upwards [eventually_lt_of_limsup_lt hx, eventually_lt_of_lt_liminf hy] with n hxn hyn
    rw [EReal.coe_lt_coe_iff] at hxn hyn
    exact abs_le.2 ⟨by linarith [neg_abs_le y, le_max_right |x| |y|],
      by linarith [le_abs_self x, le_max_left |x| |y|]⟩
  exact mapClusterPt_atTop_iff_of_tendsto_sub
    (tendsto_div_add_one_sub_div (S := fun n ↦ ∑ i ∈ Finset.range n, X i ω) hS hratio hb)

end TauCeti.Probability
