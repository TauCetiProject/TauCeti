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

On two-sided paths `ℤ → A`, the coordinate label `x ↦ x 0` is a two-sided generator of the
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

/-- **Check.** On two-sided paths `ℤ → A` the coordinate label `x ↦ x 0` is a two-sided
generator of the shift automorphism, for every measure: its labels along the powers of the shift
are the coordinates, which generate the product σ-algebra. -/
theorem twoSidedGenerator_eval_zero {A : Type*} [MeasurableSpace A] (μ : Measure (ℤ → A))
    (s : Set (ℤ → A)) (hs : MeasurableSet s) :
    ∃ t : Set (ℤ → A), MeasurableSet[⨆ k : ℤ, MeasurableSpace.comap
      (fun x ↦ Function.eval 0 (((shiftEquiv (A := A) (1 : ℤ)).toEquiv ^ k) x))
        (inferInstance : MeasurableSpace A)] t ∧ s =ᵐ[μ] t := by
  -- a coordinate `x ↦ x n` read off as the label of `f x` gives the same σ-algebra
  have comap_eq {n : ℤ} {f : (ℤ → A) → ℤ → A} (hf : ∀ x, f x 0 = x n) :
      MeasurableSpace.comap (fun x ↦ x n) (inferInstance : MeasurableSpace A) =
        MeasurableSpace.comap (fun x ↦ Function.eval 0 (f x)) inferInstance :=
    congrArg (MeasurableSpace.comap · _) (funext fun x ↦ (hf x).symm)
  refine ⟨s, ?_, Filter.EventuallyEqSet.rfl⟩
  rw [iSup_comap_zpow_eq_iSup_comap_iterate]
  refine (?_ : MeasurableSpace.pi ≤ _) s hs
  unfold MeasurableSpace.pi
  refine iSup_le fun n ↦ ?_
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact le_iSup_of_le k (le_sup_of_le_left
      (comap_eq fun x ↦ by simp [shift_iterate, shift_apply]).le)
  · exact le_iSup_of_le k (le_sup_of_le_right
      (comap_eq fun x ↦ by simp [shift_iterate, shift_apply]).le)

/-- **Check.** The two-sided fair Bernoulli shift has entropy `log 2`: the coordinate label is a
two-sided generator of rate `log 2`. -/
theorem measureEntropy_fairBernoulliTwoSided :
    measureEntropy fairBernoulliTwoSided (shift (1 : ℤ)) = ENNReal.ofReal (log 2) := by
  rw [← coe_shiftEquiv (A := Bool),
    measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator (shiftEquiv 1)
      (measurePreserving_shiftEquiv fairBit 1) measurable_coordZeroTwoSided
      (countablePartitionEntropy_ne_top _ _)
      (by rw [show coordZeroTwoSided = Function.eval 0 from funext coordZeroTwoSided_apply]
          exact twoSidedGenerator_eval_zero _),
    coe_shiftEquiv, partitionEntropyRate_fairBernoulliTwoSided]

end TauCeti.MeasureEntropyExamples
