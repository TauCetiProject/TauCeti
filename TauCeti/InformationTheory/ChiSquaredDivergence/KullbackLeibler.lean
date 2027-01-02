/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ChiSquaredDivergence.Basic
public import TauCeti.InformationTheory.RenyiDivergence.LogLikelihoodRatio

/-!
# The chi-squared bound for the Kullback–Leibler divergence

For probability measures `P` and `Q` with finite chi-squared divergence `χ²(P ‖ Q)`, the
Kullback–Leibler divergence satisfies `KL(P ‖ Q) ≤ log (1 + χ²(P ‖ Q))`. It follows from the bound
of the Kullback–Leibler divergence by the Rényi divergence of order `2`, which is
`log (1 + χ²(P ‖ Q))` since `1 + χ²(P ‖ Q)` is the Hellinger integral of order `2`. As
`log (1 + x) ≤ x`, also `KL(P ‖ Q) ≤ χ²(P ‖ Q)`, without any finiteness assumption.

## Main results

* `MeasureTheory.Measure.klDiv_le_log_one_add_chiSqDiv`: for probability measures
  with `chiSqDiv P Q ≠ ∞`,
  `klDiv P Q ≤ ENNReal.ofReal (log (1 + (chiSqDiv P Q).toReal))`.
* `MeasureTheory.Measure.klDiv_le_chiSqDiv`: for probability measures, `klDiv P Q ≤ chiSqDiv P Q`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.7, p. 90.
-/

public section

open MeasureTheory InformationTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The Kullback–Leibler divergence of probability measures is at most `log (1 + χ²(P ‖ Q))`
when the chi-squared divergence `χ²(P ‖ Q)` is finite. -/
theorem klDiv_le_log_one_add_chiSqDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : chiSqDiv P Q ≠ ∞) :
    klDiv P Q ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv P Q).toReal)) := by
  -- the Rényi divergence of order `2` is `log (1 + χ²)`, as `1 + χ²` is the Hellinger integral
  have hH := one_add_chiSqDiv_eq_hellingerIntegral P Q
  have h0 : hellingerIntegral 2 P Q ≠ 0 := hH ▸ (zero_lt_one.trans_le le_self_add).ne'
  have htop : hellingerIntegral 2 P Q ≠ ∞ := hH ▸ ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩
  refine (klDiv_le_renyiDiv one_le_two).trans_eq ?_
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top two_ne_zero (by norm_num) h0 htop, ← hH,
    ENNReal.toReal_add ENNReal.one_ne_top h, ENNReal.toReal_one]
  norm_num

/-- The Kullback–Leibler divergence of probability measures is at most their chi-squared
divergence. -/
theorem klDiv_le_chiSqDiv (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q ≤ chiSqDiv P Q := by
  by_cases h : chiSqDiv P Q = ∞
  · exact h ▸ le_top
  refine (klDiv_le_log_one_add_chiSqDiv P Q h).trans ?_
  exact ENNReal.ofReal_le_of_le_toReal
    (Real.log_one_add_le_self (neg_one_lt_zero.trans_le ENNReal.toReal_nonneg))

end MeasureTheory.Measure
