/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy
import TauCeti.MeasureTheory.Measure.Hausdorff.Frostman

/-!
# Capacitary dimension

The Hausdorff dimension of a compact subset `K` of a finite-dimensional real normed space is the
critical exponent of Riesz capacity: it is the supremum of the real `s` with
`TauCeti.capacity s K ≠ 0` (`TauCeti.dimH_eq_iSup_capacity`). This turns lower bounds for
dimension into the construction of measures of finite energy, and is how dimension estimates for
projections are proved.

* *Upper bound.* For `s > 0`, a probability measure carried by a set `A` with finite `s`-energy
  forces `μH[s] A = ∞` by the energy criterion `TauCeti.hausdorffMeasure_eq_top_of_energy_ne_top`,
  so `s ≤ dimH A`. This holds for every set in a metric space with its Borel σ-algebra
  (`TauCeti.le_dimH_of_capacity_ne_zero`).
* *Lower bound.* If `t < s < dimH K`, then `μH[s] K = ∞`, Frostman's lemma
  `TauCeti.exists_frostman_measure` gives a finite measure carried by `K` with
  `μ (closedBall x r) ≤ r ^ s`, and the shell estimate
  `TauCeti.lintegral_lintegral_edist_rpow_neg_ne_top` makes its `t`-energy finite. Normalising
  gives a probability measure carried by `K` with finite `t`-energy
  (`TauCeti.capacity_ne_zero_of_lt_dimH`). Exponents `t ≤ 0` are handled by a unit mass.

Compactness enters only through Frostman's lemma.

## Main results

* `TauCeti.le_dimH_of_capacity_ne_zero`: a set of nonzero `s`-capacity has dimension at least `s`.
* `TauCeti.capacity_ne_zero_of_lt_dimH`: a compact set has nonzero `t`-capacity for every
  `t < dimH K`.
* `TauCeti.dimH_eq_iSup_capacity`: the dimension of a compact set is the supremum of the
  exponents of nonzero capacity.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.4.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- A set of nonzero `s`-capacity in a metric space with its Borel σ-algebra has Hausdorff
dimension at least `s`. For `s ≤ 0` this is trivial; for `s > 0` it is the energy criterion. No
measurability of `A` is assumed. -/
theorem le_dimH_of_capacity_ne_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} {A : Set X} (h : capacity s A ≠ 0) : ENNReal.ofReal s ≤ dimH A := by
  rcases le_or_gt s 0 with hs | hs
  · simp [ENNReal.ofReal_of_nonpos hs]
  obtain ⟨μ, hμ, hμA, hμE⟩ := capacity_ne_zero_iff.1 h
  -- `μ` is a probability measure giving `Aᶜ` measure zero, so it charges `A`
  have hA : μ A ≠ 0 := fun h0 => by
    simpa [h0, hμA] using measure_univ_le_add_compl (μ := μ) A
  exact le_dimH_of_energy_ne_top hA hs (by rw [← energy_def]; exact hμE.ne)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- A compact subset `K` of a finite-dimensional real normed space has nonzero `t`-capacity for
every real `t < dimH K`. -/
theorem capacity_ne_zero_of_lt_dimH (hK : IsCompact K) {t : ℝ} (ht : ENNReal.ofReal t < dimH K) :
    capacity t K ≠ 0 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · exact capacity_ne_zero_of_nonpos ht0 <| ne_empty_iff_nonempty.1 fun h => by simp [h] at ht
  -- an exponent `s` with `t < s < dimH K`, for which `μH[s] K = ∞`
  obtain ⟨s, hs0, hts, hsK⟩ := ENNReal.lt_iff_exists_real_btwn.1 ht
  have hts' : t < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).1 hts
  have hH : μH[s] K ≠ 0 := by
    have := hausdorffMeasure_of_lt_dimH (d := s.toNNReal) hsK
    rw [Real.coe_toNNReal _ hs0] at this
    simp [this]
  -- a Frostman measure for the exponent `s` has finite `t`-energy
  obtain ⟨μ, hμfin, hμK, -, hball⟩ := exists_frostman_measure hK hs0 hH
  have hE : energy t μ ≠ ∞ := by
    rw [energy_def]
    exact lintegral_lintegral_edist_rpow_neg_ne_top ENNReal.one_ne_top ht0.le hts'
      (Filter.Eventually.of_forall fun x r _ _ => by rw [one_mul]; exact hball x r)
  -- and so has its normalisation to a probability measure carried by `K`
  have : IsProbabilityMeasure μ[|K] := cond_isProbabilityMeasure hμK
  refine capacity_ne_zero_iff.2 ⟨μ[|K], this, ?_, ?_⟩
  · rw [cond_apply hK.measurableSet, inter_compl_self, measure_empty, mul_zero]
  · exact (energy_cond_le μ K t).trans_lt (ENNReal.div_lt_top hE (pow_ne_zero 2 hμK))

/-- **Capacitary dimension.** The Hausdorff dimension of a compact subset `K` of a
finite-dimensional real normed space is the supremum of the real exponents `s` with
`capacity s K ≠ 0`. Exponents `s ≤ 0` contribute `ENNReal.ofReal s = 0`. -/
theorem dimH_eq_iSup_capacity (hK : IsCompact K) :
    dimH K = ⨆ (s : ℝ) (_ : capacity s K ≠ 0), ENNReal.ofReal s := by
  refine le_antisymm (le_of_forall_lt fun c hc => ?_)
    (iSup₂_le fun s hs => le_dimH_of_capacity_ne_zero hs)
  obtain ⟨t, -, hct, htK⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  exact hct.trans_le (le_iSup₂_of_le t (capacity_ne_zero_of_lt_dimH hK htK) le_rfl)

end TauCeti
