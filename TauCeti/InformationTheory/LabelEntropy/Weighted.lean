/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.MeasureTheory.Measure.Real

/-!
# Weighted finite-label entropy

The entropy of a finite measurable label plus the mean of weights evaluated at that label
is bounded by the log-sum-exp of the weights.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The finite Gibbs variational bound for an arbitrary finite measurable label. -/
theorem labelEntropy_add_integral_le_log_sum_exp {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → ι} (ha : Measurable a) (w : ι → ℝ) :
    labelEntropy μ a + (∫ x, w (a x) ∂μ) ≤ log (∑ i, exp (w i)) := by
  let p : ι → ℝ := fun i ↦ μ.real (a ⁻¹' {i})
  have hp : ∑ i, p i = 1 :=
    sum_measureReal_preimage_singleton_eq_one fun i ↦ ha (measurableSet_singleton i)
  have h := sum_mul_log_div_le (s := Finset.univ) (a := p) (b := fun i ↦ exp (w i))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ exp_pos _)
  have he (i : ι) : p i * log (p i / exp (w i)) =
      -(negMulLog (p i) + p i * w i) := by
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp [h0]
    rw [log_div h0 (exp_ne_zero _), log_exp, negMulLog]
    ring
  simp_rw [he] at h
  rw [hp, one_mul, one_div, log_inv, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    neg_le_neg_iff] at h
  rw [labelEntropy_def, integral_comp_eq_sum_measureReal_preimage_singleton ha.aemeasurable]
  exact h

end TauCeti
