/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift

/-!
# Worked example: the two-sided generator of the fair Bernoulli shift

On two-sided paths `ℤ → A`, the coordinate label `x ↦ x 0` is a two-sided generator of the
shift automorphism `SymbolicDynamics.FullShift.shiftEquiv 1` for every measure: its labels along
`e ^ k`, `k : ℤ`, are the coordinates `x ↦ x k`, which generate the product σ-algebra
(`SymbolicDynamics.FullShift.iSup_comap_shiftEquiv_zpow_apply_zero`). By the
Kolmogorov–Sinai theorem for two-sided generators
(`TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator`), the two-sided fair
Bernoulli shift has entropy exactly `log 2`.
-/

public section

open MeasureTheory Real TauCeti SymbolicDynamics.FullShift
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- **Check.** On two-sided paths `ℤ → A` the coordinate label `x ↦ x 0` is a two-sided
generator of the shift automorphism, for every measure: its labels along the powers of the shift
are the coordinates, which generate the product σ-algebra. -/
theorem eval_zero_twoSidedGenerator_shiftEquiv {A : Type*} [MeasurableSpace A]
    (μ : Measure (ℤ → A)) (s : Set (ℤ → A)) (hs : MeasurableSet s) :
    ∃ t : Set (ℤ → A), MeasurableSet[⨆ k : ℤ, MeasurableSpace.comap
      (fun x ↦ ((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x 0)
        (inferInstance : MeasurableSpace A)] t ∧ s =ᵐ[μ] t :=
  ⟨s, by rwa [iSup_comap_shiftEquiv_zpow_apply_zero], by rfl⟩

/-- **Check.** The two-sided fair Bernoulli shift has entropy `log 2`: the coordinate label is a
two-sided generator of rate `log 2`. -/
theorem measureEntropy_fairBernoulliTwoSided :
    measureEntropy fairBernoulliTwoSided (shift (1 : ℤ)) = ENNReal.ofReal (log 2) := by
  rw [← coe_shiftEquiv (A := Bool),
    measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator (shiftEquiv 1)
      (measurePreserving_shiftEquiv fairBit 1) measurable_coordZeroTwoSided
      (countablePartitionEntropy_ne_top _ _)
      (by rw [show coordZeroTwoSided = Function.eval 0 from funext coordZeroTwoSided_apply]
          exact eval_zero_twoSidedGenerator_shiftEquiv _),
    coe_shiftEquiv, partitionEntropyRate_fairBernoulliTwoSided]

end TauCeti.MeasureEntropyExamples
