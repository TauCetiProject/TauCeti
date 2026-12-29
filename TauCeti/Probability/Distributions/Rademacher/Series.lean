/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Norms of Rademacher series

For an unconditionally convergent series in Bochner Lᵖ with independent real signs,
the norm of its sum is the least upper bound of the finite Rademacher moments.
This identifies the quantity in finite randomization tests on a Banach space with
a norm on any probability space carrying the signs.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

/-- The norm of a Rademacher series in Lᵖ is the supremum of the moments of its
finite subsums, for `1 ≤ p < ∞`. The index type can be uncountable. -/
theorem ProbabilityTheory.iIndepFun.isLUB_rademacherMoment_of_hasSum
    {Ω ι E : Type*} [MeasurableSpace Ω] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ι → Lp ℝ p μ}
    (hi : iIndepFun (fun i ↦ ⇑(r i)) μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ)
    (hp : p ≠ ∞) {x : ι → E} {F : Lp E p μ}
    (hF : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (x i)).compLp (r i)) F) :
    IsLUB (Set.range fun s : Finset ι ↦ rademacherMoment p.toReal (fun i : s ↦ x i)) ‖F‖ := by
  have hp₁ : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  refine isLUB_of_tendsto_atTop (rademacherMoment_subtype_monotone hp₁ x)
    (hF.norm.congr fun s ↦ ?_)
  rw [← toReal_eNorm, hi.eNorm_sum_toSpanSingleton_compLp_eq_lawNorm hr]
  have h := Measure.lawNorm_rademacherMeasure (zero_lt_one.trans_le hp₁) (fun i : s ↦ x i)
  rw [ENNReal.ofReal_toReal hp] at h
  rw [h, ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)]
