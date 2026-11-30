/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.TwoSidedGenerator
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Bernoulli
import TauCeti.Dynamics.Ergodic.MeasureEntropy.InvertibleGenerator
import TauCeti.InformationTheory.PartitionEntropy.ProductMeasure

/-!
# Worked example: the two-sided generator of the fair Bernoulli shift

On two-sided paths `ℤ → A`, the coordinate label `x ↦ x 0` is a two-sided generator of the
shift automorphism `SymbolicDynamics.FullShift.shiftEquiv 1` for every measure: its labels along
`e ^ k`, `k : ℤ`, are the coordinates `x ↦ x k`, which generate the product σ-algebra
(`SymbolicDynamics.FullShift.iSup_comap_shiftEquiv_zpow_apply_zero`). By the
Kolmogorov–Sinai theorem for two-sided generators
(`TauCeti.measureEntropy_eq_partitionEntropyRate_of_twoSidedGenerator`), the two-sided fair
Bernoulli shift has entropy exactly `log 2`.

The coordinate label is a two-sided but not a one-sided generator once the alphabet law `p` is not
a Dirac mass: an invertible system with a one-sided generator has entropy `0`
(`MeasurableEquiv.measureEntropy_eq_zero_of_generator`), while the shift has entropy `H(p) > 0`
(`TauCeti.measureEntropy_bernoulliShift_twoSided`, `TauCeti.countablePartitionEntropy_eq_zero_iff`).
In particular it is not a one-sided generator of the two-sided fair Bernoulli shift.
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

/-! ### The coordinate label is not a one-sided generator -/

/-- **Check.** For a law `p` on a countable alphabet that is not a Dirac mass and has finite
entropy, the coordinate label `x ↦ x 0` is not a one-sided generator of the two-sided Bernoulli
shift: an invertible system with a one-sided generator has entropy `0`, while this shift has entropy
`H(p) > 0`. -/
theorem not_eval_zero_generator_shift_infinitePi {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (p : Measure A) [IsProbabilityMeasure p]
    (hp : ∀ a, p ≠ Measure.dirac a) (hH : countablePartitionEntropy p id ≠ ∞) :
    ¬ ∀ s : Set (ℤ → A), MeasurableSet s → ∃ t : Set (ℤ → A), MeasurableSet[⨆ k : ℕ,
      MeasurableSpace.comap (fun x ↦ (shift (1 : ℤ))^[k] x 0)
        (inferInstance : MeasurableSpace A)] t ∧ s =ᵐ[Measure.infinitePi fun _ : ℤ ↦ p] t := by
  intro hgen
  have hH' : countablePartitionEntropy (Measure.infinitePi fun _ : ℤ ↦ p) (fun x ↦ x 0) ≠ ∞ := by
    rwa [countablePartitionEntropy_eval_infinitePi]
  have h0 := (shiftEquiv (A := A) (1 : ℤ)).measureEntropy_eq_zero_of_generator
    (measurePreserving_shiftEquiv p 1) (measurable_pi_apply 0) hH'
    (by rw [coe_shiftEquiv]; exact hgen)
  rw [coe_shiftEquiv, measureEntropy_bernoulliShift_twoSided,
    countablePartitionEntropy_eq_zero_iff measurable_id] at h0
  obtain ⟨a, ha⟩ := h0
  refine hp a (Measure.ext_of_singleton fun b ↦ ?_)
  rcases eq_or_ne b a with rfl | hba
  · simpa using ha
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hba.symm)]
    refine measure_mono_null (fun x hx ↦ ?_)
      ((prob_compl_eq_zero_iff (measurableSet_singleton a)).mpr (by simpa using ha))
    simp only [Set.mem_singleton_iff] at hx
    simpa [hx] using hba

/-- **Check.** The coordinate label `x ↦ x 0` is a two-sided generator of the two-sided fair
Bernoulli shift (`eval_zero_twoSidedGenerator_shiftEquiv`) but not a one-sided generator. -/
theorem not_eval_zero_generator_fairBernoulliTwoSided :
    ¬ ∀ s : Set (ℤ → Bool), MeasurableSet s → ∃ t : Set (ℤ → Bool), MeasurableSet[⨆ k : ℕ,
      MeasurableSpace.comap (fun x ↦ (shift (1 : ℤ))^[k] x 0)
        (inferInstance : MeasurableSpace Bool)] t ∧ s =ᵐ[fairBernoulliTwoSided] t := by
  refine not_eval_zero_generator_shift_infinitePi fairBit (fun a h ↦ ?_)
    (countablePartitionEntropy_ne_top _ _)
  have := congrArg (· {!a}) h
  simp at this

end TauCeti.MeasureEntropyExamples
