/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecificLimits.RpowIncrements
import TauCeti.Probability.Independence.Growth

/-!
# Failure of the law of the iterated logarithm without second moments

Let `X 0, X 1, …` be independent, identically distributed real random variables with partial sums
`S n = ∑ k < n, X k`. The Hartman–Wintner law of the iterated logarithm
(`TauCeti.Probability.hartman_wintner`) assumes a finite second moment. This file shows that the
assumption cannot be weakened to a finite moment of a lower order: if `E|X 0| ^ p = ∞` for some
`0 < p < 2`, then almost surely `S n / √(2 n log log n)` is unbounded, whether or not `X 0` is
centred.

On a path along which `S n / √(2 n log log n)` stays bounded, `S n / n ^ (1 / p)` tends to `0`, as
`1 / p > 1 / 2`; hence so does `|X n| ^ p / n`. But if `|X 0| ^ p` is not integrable, then by the
second Borel–Cantelli lemma `|X n| ^ p / n` is almost surely unbounded.

## Main results

* `TauCeti.Probability.ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top`: if `|X 0| ^ p` is not
  integrable for some `0 < p < 2`, then almost surely the upper limit of
  `|S n / √(2 n log log n)|` is `⊤`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Exercise 8.5.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- A real sequence that is bounded on the scale `√(2 * n * log (log n))` is negligible against
`n ^ (1 / p)` for `0 < p < 2`. -/
private theorem tendsto_div_rpow_of_isBoundedUnder {S : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hS : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ |S n / √(2 * n * log (log n))|) :
    Tendsto (fun n : ℕ ↦ S n / (n : ℝ) ^ (1 / p)) atTop (𝓝 0) := by
  have h := isBoundedUnder_le_mul_tendsto_zero (f := fun n : ℕ ↦ S n / √(2 * n * log (log n))) hS
    (TauCeti.tendsto_sqrt_two_mul_log_log_div_rpow (one_div_lt_one_div_of_lt hp hp2))
  refine h.congr' ?_
  filter_upwards [TauCeti.tendsto_sqrt_mul_log_log.eventually_gt_atTop 0] with n hn
  have ha : 0 < √(2 * n * log (log n)) :=
    hn.trans_le (sqrt_le_sqrt (by nlinarith [sqrt_pos.1 hn]))
  exact div_mul_div_cancel₀ ha.ne'

/-- **The law of the iterated logarithm fails without second moments** (Durrett, Exercise 8.5.1).
Let `X 0, X 1, …` be independent and identically distributed with `E|X 0| ^ p = ∞` for some
`0 < p < 2`. Then almost surely `(∑ k < n, X k) / √(2 * n * log (log n))` is unbounded: the upper
limit of its absolute value, taken in `EReal`, is `⊤`. -/
theorem ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hindep : iIndepFun X P) {p : ℝ} (hp : 0 < p)
    (hp2 : p < 2) (hX : ¬ Integrable (fun ω ↦ |X 0 ω| ^ p) P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      ((|(∑ k ∈ range n, X k ω) / √(2 * n * log (log n))| : ℝ) : EReal)) atTop = ⊤ := by
  have hm : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  filter_upwards [(hindep.comp (fun _ x ↦ |x| ^ p) fun _ ↦ hm)
    |>.ae_frequently_lt_div_of_not_integrable (fun k ↦ (hident k).comp hm)
      (.of_forall fun _ ↦ rpow_nonneg (abs_nonneg _) p) hX] with ω hω
  by_contra htop
  obtain ⟨C, hC, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 htop)
  have hS := tendsto_div_rpow_of_isBoundedUnder (S := fun n ↦ ∑ k ∈ range n, X k ω) hp hp2
    (isBoundedUnder_of_eventually_le ((eventually_lt_of_limsup_lt hC).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.1 hn).le))
  have hlim := TauCeti.tendsto_abs_sub_rpow_div_of_tendsto_div_rpow hp hS
  simp only [sum_range_succ, add_sub_cancel_left] at hlim
  obtain ⟨n, hn, hn'⟩ := ((hω 1).and_eventually (hlim.eventually_lt_const one_pos)).exists
  exact hn.not_gt hn'

end TauCeti.Probability
