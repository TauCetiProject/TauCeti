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
import TauCeti.Topology.Instances.EReal

/-!
# Failure of the law of the iterated logarithm under an infinite moment of order less than `2`

Let `X 0, X 1, …` be independent, identically distributed real random variables with partial sums
`S n = ∑ k < n, X k`. If `E|X 0| ^ p = ∞` for some `p > 0`, then almost surely `S n / n ^ (1 / p)`
is unbounded, whether or not `X 0` is centred. Indeed, on a path along which `S n / n ^ (1 / p)`
stays bounded, `|X n| ^ p / n` stays bounded too. But if `|X 0| ^ p` is not integrable, then by the
second Borel–Cantelli lemma `|X n| ^ p / n` is almost surely unbounded.

The Hartman–Wintner law of the iterated logarithm (`TauCeti.Probability.hartman_wintner`) assumes a
finite second moment. If `p < 2`, then `√(2 n log log n)` is negligible against `n ^ (1 / p)`, so
`S n / √(2 n log log n)` is almost surely unbounded as well: the assumption cannot be weakened to a
finite moment of a lower order. The case of an infinite second moment with all moments of order
less than `2` finite is not covered here.

## Main results

* `TauCeti.Probability.ae_limsup_abs_sum_div_rpow_eq_top`: if `|X 0| ^ p` is not integrable for
  some `p > 0`, then almost surely the upper limit of `|S n / n ^ (1 / p)|` is `⊤`.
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

/-- **Partial sums are unbounded on the scale `n ^ (1 / p)` if the moment of order `p` is
infinite.** Let `X 0, X 1, …` be independent and identically distributed with `E|X 0| ^ p = ∞` for
some `p > 0`. Then almost surely `(∑ k < n, X k) / n ^ (1 / p)` is unbounded: the upper limit of its
absolute value, taken in `EReal`, is `⊤`. -/
theorem ae_limsup_abs_sum_div_rpow_eq_top
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hindep : iIndepFun X P) {p : ℝ} (hp : 0 < p)
    (hX : ¬ Integrable (fun ω ↦ |X 0 ω| ^ p) P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      ((|(∑ k ∈ range n, X k ω) / (n : ℝ) ^ (1 / p)| : ℝ) : EReal)) atTop = ⊤ := by
  have hm : Measurable fun x : ℝ ↦ |x| ^ p := continuous_abs.measurable.pow_const p
  filter_upwards [(hindep.comp (fun _ x ↦ |x| ^ p) fun _ ↦ hm)
    |>.ae_frequently_lt_div_of_not_integrable (fun k ↦ (hident k).comp hm)
      (.of_forall fun _ ↦ rpow_nonneg (abs_nonneg _) p) hX] with ω hω
  by_contra htop
  have hbdd := TauCeti.isBoundedUnder_abs_sub_rpow_div_of_isBoundedUnder_div_rpow
    (s := fun n ↦ ∑ k ∈ range n, X k ω) hp (EReal.isBoundedUnder_le_of_limsup_ne_top htop)
  simp only [sum_range_succ, add_sub_cancel_left] at hbdd
  obtain ⟨C, hC⟩ := hbdd.eventually_le
  obtain ⟨n, hn, hn'⟩ := ((hω C).and_eventually hC).exists
  exact hn.not_ge hn'

/-- **The law of the iterated logarithm fails if a moment of order less than `2` is infinite**
(Durrett, Exercise 8.5.1). Let `X 0, X 1, …` be independent and identically distributed with
`E|X 0| ^ p = ∞` for some `0 < p < 2`. Then almost surely
`(∑ k < n, X k) / √(2 * n * log (log n))` is unbounded: the upper limit of its absolute value, taken
in `EReal`, is `⊤`. -/
theorem ae_limsup_abs_sum_div_sqrt_two_mul_log_log_eq_top
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hindep : iIndepFun X P) {p : ℝ} (hp : 0 < p)
    (hp2 : p < 2) (hX : ¬ Integrable (fun ω ↦ |X 0 ω| ^ p) P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      ((|(∑ k ∈ range n, X k ω) / √(2 * n * log (log n))| : ℝ) : EReal)) atTop = ⊤ := by
  filter_upwards [ae_limsup_abs_sum_div_rpow_eq_top hident hindep hp hX] with ω hω
  by_contra htop
  have hlim := (TauCeti.tendsto_div_rpow_of_isBoundedUnder_div_sqrt_two_mul_log_log
    (one_div_lt_one_div_of_lt hp hp2) (EReal.isBoundedUnder_le_of_limsup_ne_top htop)).abs
  exact EReal.coe_ne_top _
    (((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq.symm.trans hω)

end TauCeti.Probability
