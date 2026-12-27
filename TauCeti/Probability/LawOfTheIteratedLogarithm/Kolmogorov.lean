/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Bernstein.Maximal
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Probability.LawOfTheIteratedLogarithm.UpperHalf

/-!
# The upper half of Kolmogorov's law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ i < n, X i` and let `B n = ∑ i < n, E[X i ^ 2]` be the variance of `S n`. Kolmogorov's
law of the iterated logarithm says that if `B n → ∞` and `|X n| ≤ m n` for constants with
`m n = o(√(B (n + 1) / log (log (B (n + 1)))))`, then almost surely the upper and lower limits
of `S n / √(2 * B n * log (log (B n)))` are `1` and `-1`. This file proves the inequalities
`limsup ≤ 1` and `-1 ≤ liminf`; the first needs only the upper bounds `X n ≤ m n`, the second
only the lower bounds `-m n ≤ X n`.

The proof is Kolmogorov's (§2). It is the case `v = 1` of
`ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_log_log`, the upper bound
along a monotone clock `B` with `∑ i < n, E[X i ^ 2] ≤ v * B n`, here the variance itself. The
condition on `m` makes the summands `X i`, `i < n`, at most `η * √(B n / log (log (B n)))` for
large `n`, with `η` as small as we like (`TauCeti.eventually_forall_le_mul_sqrt_div_log_log`), so
every `c > 1` is admissible.

Upper and lower limits are taken in `EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log`: for every
  `c > 1`, almost surely `S n < c * √(2 * B n * log (log (B n)))` for all large `n`;
* `ProbabilityTheory.iIndepFun.ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one`: almost
  surely the upper limit of `S n / √(2 * B n * log (log (B n)))` is at most `1`;
* `ProbabilityTheory.iIndepFun.ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log`:
  almost surely its lower limit is at least `-1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135: conditions I and II on p. 126, and the upper half in §2, pp. 132–133.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}

/-- **Kolmogorov's upper bound along variance blocks.** Let `X` be an independent family of
square-integrable real random variables with mean `0`, let `B n = ∑ i < n, E[X i ^ 2]` and
suppose `B n → ∞`. Suppose that `X k ≤ m k` almost surely for constants `m k` with
`m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then for every `c > 1`, almost surely
`∑ i < n, X i < c * √(2 * B n * log (log (B n)))` for all large `n`. -/
theorem ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0))
    {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ i ∈ range n, X i ω < c * √(2 * B n * log (log (B n))) := by
  have hc0 : 0 < c := by linarith
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [hB, hB, sum_range_succ]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)
  -- Summand bounds `η * √(B n / log (log (B n)))` with `η * c = c ^ 2 - 1`.
  set η := (c ^ 2 - 1) / c
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hη : 0 < η := div_pos hc2 hc0
  have hηc : η * c = c ^ 2 - 1 := div_mul_cancel₀ _ hc0.ne'
  have hsqrt2 : √2 / 3 < 1 := by
    rw [div_lt_one three_pos, sqrt_lt' three_pos]
    norm_num
  refine h_indep.ae_eventually_sum_lt_mul_sqrt_two_mul_log_log hX hmean hBmono hBtop (v := 1)
    (η := η) (fun n ↦ (hB n).symm.le.trans_eq (one_mul _).symm) ?_ hc0 ?_
  · filter_upwards [hBtop.eventually (TauCeti.eventually_forall_le_mul_sqrt_div_log_log
      (b := fun k ↦ B (k + 1)) (hBtop.comp (tendsto_add_atTop_nat 1)) hm hη)] with n hn k hk
    exact (hb k).mono fun ω hω ↦ hω.trans (hn k (hBmono (by omega)))
  · rw [mul_assoc, hηc]
    nlinarith [mul_lt_mul_of_pos_right hsqrt2 hc2]

/-- **The upper half of Kolmogorov's law of the iterated logarithm** (Kolmogorov 1929, §2). Let
`X` be an independent family of square-integrable real random variables with mean `0`, let
`B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `X k ≤ m k` almost surely for
constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely the
upper limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is at most
`1`. -/
theorem ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one (hindep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, limsup (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop ≤ 1 := by
  have h := ae_all_iff.2 fun k : ℕ ↦
    hindep.ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log hX hmean hb hB hBtop hm
      (c := 1 + 1 / ((k : ℝ) + 1)) (lt_add_of_pos_right 1 Nat.one_div_pos_of_nat)
  have hpos : ∀ᶠ n in atTop, 0 < √(2 * B n * log (log (B n))) :=
    (TauCeti.tendsto_sqrt_two_mul_log_log_atTop.comp hBtop).eventually_gt_atTop 0
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 1) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    rw [add_zero] at h0
    simpa only [EReal.coe_one, Function.comp_def] using
      (continuous_coe_real_ereal.tendsto 1).comp h0
  refine ge_of_tendsto' hlim fun k ↦ limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω k, hpos] with n hn hn0
  exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ hn0).2 hn.le)

/-- **The lower limit in Kolmogorov's law of the iterated logarithm is at least `-1`.** Let `X` be
an independent family of square-integrable real random variables with mean `0`, let
`B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `-m k ≤ X k` almost surely for
constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely the
lower limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is at least
`-1`. -/
theorem ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log (hindep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, -m k ≤ X k ω)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, -1 ≤ liminf (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop := by
  have h := ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one (X := -X)
    (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun k ↦ (hX k).neg)
    (fun k ↦ by simpa [integral_neg] using hmean k)
    (fun k ↦ (hb k).mono fun ω hω ↦ by simp only [Pi.neg_apply]; linarith)
    (fun n ↦ by simpa only [Pi.neg_apply, neg_sq] using hB n) hBtop hm
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg] at hω
  rw [EReal.neg_le, ← EReal.limsup_neg]
  exact hω

end ProbabilityTheory.iIndepFun
