/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Worked example: the two-sided generator of the fair Bernoulli shift

On two-sided paths `ℤ → Bool`, the coordinate label `x ↦ x 0` is a two-sided generator of the
shift automorphism `SymbolicDynamics.FullShift.shiftEquiv 1` for every measure: its labels along
`e ^ k`, `k : ℤ`, are the coordinates `x ↦ x k`, which generate the product σ-algebra. By the
Kolmogorov–Sinai theorem for two-sided generators
(`TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator`), the two-sided fair
Bernoulli shift has entropy exactly `log 2`.
-/

public section

open MeasureTheory Real TauCeti SymbolicDynamics.FullShift
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- **Check.** On two-sided paths the coordinate label is a two-sided generator of the shift
automorphism, for every measure: its labels along the powers of the shift generate the product
σ-algebra. -/
theorem coordZeroTwoSided_isTwoSidedGenerator (μ : Measure (ℤ → Bool)) (s : Set (ℤ → Bool))
    (hs : MeasurableSet s) :
    ∃ t : Set (ℤ → Bool), MeasurableSet[⨆ k : ℤ, MeasurableSpace.comap
      (fun x ↦ coordZeroTwoSided (((shiftEquiv (A := Bool) (1 : ℤ)).toEquiv ^ k) x))
        (inferInstance : MeasurableSpace Bool)] t ∧ s =ᵐ[μ] t := by
  refine ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  rw [iSup_comap_zpow_eq_iSup_comap_iterate]
  refine (iSup_le fun n ↦ ?_ : MeasurableSpace.pi ≤ _) s hs
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine le_iSup_of_le k (le_sup_of_le_left ?_)
    rw [show (fun x ↦ coordZeroTwoSided ((shiftEquiv (A := Bool) (1 : ℤ)).toEquiv^[k] x)) =
      fun x ↦ x k from funext fun x ↦ by simp [shift_iterate, shift_apply]]
  · refine le_iSup_of_le k (le_sup_of_le_right ?_)
    rw [show (fun x ↦ coordZeroTwoSided ((shiftEquiv (A := Bool) (1 : ℤ)).toEquiv.symm^[k] x)) =
      fun x ↦ x (-k) from funext fun x ↦ by simp [shift_iterate, shift_apply]]

/-- **Check.** The two-sided fair Bernoulli shift has entropy `log 2`: the coordinate label is a
two-sided generator of rate `log 2`. -/
theorem measureEntropy_fairBernoulliTwoSided :
    measureEntropy fairBernoulliTwoSided (shift (1 : ℤ)) = ENNReal.ofReal (log 2) := by
  rw [← coe_shiftEquiv (A := Bool),
    measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator (shiftEquiv 1)
      (measurePreserving_shiftEquiv fairBit 1) measurable_coordZeroTwoSided
      (countablePartitionEntropy_ne_top _ _) (coordZeroTwoSided_isTwoSidedGenerator _),
    coe_shiftEquiv, partitionEntropyRate_fairBernoulliTwoSided]

end TauCeti.MeasureEntropyExamples
