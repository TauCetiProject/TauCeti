/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic

/-!
# Descent probabilities of nearest-neighbor integer walks

The walk `integerWalk p` steps up with probability `p` and down with probability `1 - p`. If
`0 < p`, then from `n` levels above `a` it ever descends to `a` with probability at most
`((1 - p) / p) ^ n`
(`TauCeti.Probability.integerWalk_markovChainLaw_dirac_setOf_exists_le_le`). For `p > 1 / 2` the
ratio is less than one, so the walk started above `a` stays above `a` forever with positive
probability. For `p ≤ 1 / 2` the bound is trivial.

The proof compares the descent probability with the function `y ↦ ((1 - p) / p) ^ (y - a)`, which is
harmonic for the walk above `a`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.3.2 and
  Example 1.3.3 (gambler's ruin).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- **Gambler's ruin bound.** For `0 < p`, the walk started `n` levels above `a` ever reaches a
level `≤ a` with probability at most `((1 - p) / p) ^ n`. -/
theorem integerWalk_markovChainLaw_dirac_setOf_exists_le_le {p : unitInterval} (hp : 0 < (p : ℝ))
    (a : ℤ) (n : ℕ) :
    markovChainLaw (Measure.dirac (a + n)) (integerWalk p) {ω | ∃ k, ω k ≤ a} ≤
      ENNReal.ofReal ((1 - p) / p) ^ n := by
  set r : ℝ := (1 - p) / p with hr
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.property.2
  have hr0 : 0 ≤ r := div_nonneg hq hp.le
  have hset : {ω : ℕ → ℤ | ∃ k, ω k ≤ a} = {ω | Function.hittingAfter ω (Set.Iic a) 0 ≠ ⊤} := by
    ext ω
    simp [Function.hittingAfter_eq_top_iff]
  have h := markovChainLaw_dirac_hittingAfter_ne_top_le (κ := integerWalk p) (A := Set.Iic a)
    measurableSet_Iic (h := fun y => ENNReal.ofReal (r ^ (y - a).toNat))
    (fun y hy => by simp [Int.toNat_eq_zero.2 (sub_nonpos.2 (Set.mem_Iic.1 hy))]) (fun y hy => ?_)
    (a + n)
  · simpa [hset, ENNReal.ofReal_pow hr0] using h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = a + m + 1 :=
      ⟨(y - a - 1).toNat, by rw [Set.mem_Iic] at hy; omega⟩
    have h1 : (a + m + 1 + 1 - a).toNat = m + 2 := by omega
    have h2 : (a + m + 1 - 1 - a).toNat = m := by omega
    have h3 : (a + m + 1 - a).toNat = m + 1 := by omega
    have hp1 : (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal p := by
      rw [← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
    have hq1 : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by
      rw [← unitInterval.coe_symm_eq, ← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
    rw [integerWalk_apply, lintegral_bernoulliMeasure]
    simp only [h1, h2, h3, ENNReal.smul_def, smul_eq_mul, hp1, hq1]
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpr : (p : ℝ) * r = 1 - p := by rw [hr]; field_simp
    linear_combination (r ^ (m + 1) - r ^ m) * hpr

end TauCeti.Probability
