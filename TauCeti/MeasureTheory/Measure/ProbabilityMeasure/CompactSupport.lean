/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Approximation of probability measures by compactly supported ones

A tight probability measure `ν` is a weak limit of probability measures with compact support, namely
of its conditionings `ν[|K j]` on compact sets `K j` whose masses tend to `1`. Every Borel
probability measure on a complete separable metric space, for instance on `ℝ`, is tight
(`MeasureTheory.isTightMeasureSet_singleton`), so statements that are stable under weak limits
extend from compactly supported probability measures to all of them.

## Main results

* `MeasureTheory.ProbabilityMeasure.exists_tendsto_isCompact_support`: a tight probability measure
  is the weak limit of a sequence of probability measures with compact support.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

-- `_root_` selects the class rather than Mathlib's instance `ProbabilityMeasure.R1Space`.
/-- A tight probability measure is the weak limit of a sequence of probability measures with compact
support. Every Borel probability measure on a complete separable metric space is tight, by
`MeasureTheory.isTightMeasureSet_singleton`. -/
theorem ProbabilityMeasure.exists_tendsto_isCompact_support {X : Type*} [TopologicalSpace X]
    [_root_.R1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : ProbabilityMeasure X}
    (hν : IsTightMeasureSet {(ν : Measure X)}) :
    ∃ νs : ℕ → ProbabilityMeasure X,
      (∀ j, IsCompact (νs j : Measure X).support) ∧ Tendsto νs atTop (𝓝 ν) := by
  obtain ⟨K, hK, hKν, -⟩ := hν.exists_seq_isCompact_measure_compl_le
  -- The closures `C j` of `K (j + 2)` are compact and miss a mass of at most `(j + 2)⁻¹ < 1`.
  let C (j : ℕ) : Set X := closure (K (j + 2))
  have hC (j : ℕ) : MeasurableSet (C j) := isClosed_closure.measurableSet
  have hCν (j : ℕ) : (ν : Measure X) (C j)ᶜ ≤ ((j + 2 : ℕ) : ℝ≥0∞)⁻¹ :=
    (measure_mono (Set.compl_subset_compl.2 subset_closure)).trans (hKν _ _ rfl)
  have hC₀ (j : ℕ) : (ν : Measure X) (C j) ≠ 0 := fun h ↦ by
    have h₁ := (prob_compl_eq_one_iff (hC j)).2 h ▸ hCν j
    exact h₁.not_gt (ENNReal.inv_lt_one.2 (by exact_mod_cast (by omega : 1 < j + 2)))
  have hlim : Tendsto (fun j ↦ (ν : Measure X).real (C j)) atTop (𝓝 1) := by
    have h : Tendsto (fun j ↦ (ν : Measure X).real (C j)ᶜ) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2))
          (fun _ ↦ zero_le) hCν
    simpa only [probReal_compl_eq_one_sub (hC _), sub_sub_cancel, sub_zero] using h.const_sub 1
  refine ⟨fun j ↦ ⟨ProbabilityTheory.cond ν (C j), ProbabilityTheory.cond_isProbabilityMeasure
    (hC₀ j)⟩, fun j ↦ ?_, ProbabilityMeasure.tendsto_of_coe_eq_cond (.of_forall fun _ ↦ rfl) hlim⟩
  refine (hK (j + 2)).closure.of_isClosed_subset Measure.isClosed_support ?_
  rw [ProbabilityMeasure.coe_mk, ProbabilityTheory.cond,
    Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))]
  exact Measure.support_restrict_subset.trans (by simp [C])

end MeasureTheory
