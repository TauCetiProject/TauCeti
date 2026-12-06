/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# Ordered couplings on Polish spaces

Stochastic comparison on a Polish space with closed order relation is equivalent to the
existence of a coupling carried by ordered pairs. Thus comparison on measurable upper sets
can be realized by almost surely ordered random variables with the prescribed laws.

The proof uses Kantorovich duality for the cost equal to one on unordered pairs and zero on
ordered pairs. Compact upper closures compare the distributions of the dual potentials, so
every feasible pair has nonpositive value. An optimal coupling consequently has zero mass on
unordered pairs.

## References

* S. T. Rachev and L. Rüschendorf, *Mass Transportation Problems*, vol. I, Springer, 1998,
  Theorem 3.5.5, pp. 146–147.
* T. M. Liggett, *Interacting Particle Systems*, Springer, 1985, Chapter II, Theorem 2.4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  [Preorder α] [OrderClosedTopology α] {μ ν : Measure α}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem transportCost_indicator_not_le_eq_zero (h : StochasticLE μ ν) :
    transportCost ({z : α × α | ¬ z.1 ≤ z.2}.indicator (fun _ ↦ (1 : ℝ≥0∞))) μ ν = 0 := by
  have hc := (isClosed_le_prod (α := α)).isOpen_compl.lowerSemicontinuous_indicator
    (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)
  apply le_antisymm _ zero_le
  refine (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    (μ := μ) (ν := ν) hc).2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  apply le_of_eq
  apply ENNReal.ofReal_eq_zero.mpr
  have hfg : ∀ x y, x ≤ y → φ x ≤ (-ψ) y := by
    intro x y hxy
    have hi := hfeas.ofReal_add_le x y
    simp only [mem_compl_iff, mem_ofPred_eq, not_not, hxy,
      indicator_of_notMem, nonpos_iff_eq_zero] at hi
    have := ENNReal.ofReal_eq_zero.mp hi
    simp only [neg_apply]
    linarith
  have hm := h.map_of_forall_le φ.continuous.measurable (-ψ).continuous.measurable hfg
  have hφ : Integrable id (μ.map φ) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      φ.continuous.measurable.aemeasurable).2 (φ.integrable μ)
  have hψ : Integrable id (ν.map (-ψ)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (-ψ).continuous.measurable.aemeasurable).2 ((-ψ).integrable ν)
  have hi := hm.integral_le monotone_id measurable_id hφ hψ
  rw [integral_map φ.continuous.measurable.aemeasurable aestronglyMeasurable_id,
    integral_map (-ψ).continuous.measurable.aemeasurable aestronglyMeasurable_id] at hi
  simp only [id_eq, neg_apply, integral_neg] at hi
  rw [kantorovichDualValue_def]
  linarith

/-- **The ordered-coupling theorem.** For Borel probability measures on a Polish space whose
order relation is closed, stochastic comparison is equivalent to the existence of an almost
surely ordered coupling. A preorder suffices; antisymmetry is not required. -/
theorem stochasticLE_iff_exists_isCoupling (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    StochasticLE μ ν ↔ ∃ π : Measure (α × α), IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2 := by
  constructor
  · intro h
    have hc := (isClosed_le_prod (α := α)).isOpen_compl.lowerSemicontinuous_indicator
      (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)
    obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν hc
    refine ⟨π, hπ.toIsCoupling, ?_⟩
    have hz := (lintegral_eq_zero_iff hc.measurable).mp
      (hπ.lintegral_eq.trans (transportCost_indicator_not_le_eq_zero h))
    filter_upwards [hz] with z hz
    by_contra hn
    simp [hn] at hz
  · rintro ⟨π, hπ, hle⟩
    exact hπ.stochasticLE_of_ae_fst_le_snd hle

end TauCeti
