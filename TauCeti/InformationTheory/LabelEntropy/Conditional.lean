/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Conditional entropy as an average

For finite labels, conditional entropy is the average of the entropies under the conditional
probability measures on the fibres of the conditioning label. Fibres of mass zero contribute
zero. The algebraic identity holds for every measure and needs only measurable conditioning fibres.
It allows entropy inequalities for probability measures to be applied separately on each fibre.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, §1.4.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]
  {μ : Measure Ω}

/-- Conditional entropy is the average of the entropies under the conditional measures on the
fibres of the conditioning label. Zero-mass fibres contribute zero. -/
theorem condLabelEntropy_eq_sum_mul_labelEntropy_cond (X : Ω → A) (Y : Ω → B)
    (hY : ∀ b, MeasurableSet (Y ⁻¹' {b})) :
    condLabelEntropy μ X Y =
      ∑ b, μ.real (Y ⁻¹' {b}) * labelEntropy μ[|Y ⁻¹' {b}] X := by
  rw [condLabelEntropy_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [labelEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cond_real_apply (hY b).nullMeasurableSet, Set.inter_comm (Y ⁻¹' {b}), mul_negMulLog_div]

end TauCeti
