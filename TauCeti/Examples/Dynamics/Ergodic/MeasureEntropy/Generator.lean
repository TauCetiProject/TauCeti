/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Worked example: generators of Bernoulli shifts

Checks for the Kolmogorov–Sinai theorem for one-sided generators
(`TauCeti.measureEntropy_eq_partitionEntropyRate_of_generator`):

* On one-sided paths `ℕ → α`, the coordinate label `x ↦ x 0` is a one-sided generator of the
  shift for every measure: the labels `x ↦ x k` generate the product σ-algebra exactly
  (`TauCeti.Probability.iSup_comap_shift_iterate_apply_zero`). Hence the fair Bernoulli shift has
  entropy exactly `log 2`.
* For a Dirac law `p = δ_a`, the two-sided shift on `ℤ → α` with the i.i.d. law of `p` is a point
  modulo null sets: the law is the Dirac mass at the constant path, every measurable set agrees
  with `∅` or `univ` almost everywhere, and the coordinate label is a one-sided generator. The
  system has entropy `0`, and, for a countable alphabet, so has the generator's rate.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

variable {α : Type*} [MeasurableSpace α]

/-- **Check.** On one-sided paths the coordinate label `x ↦ x 0` is a one-sided generator of the
shift, for every measure: the shifted labels generate the product σ-algebra. -/
theorem eval_zero_generator_shift (μ : Measure (ℕ → α)) (s : Set (ℕ → α))
    (hs : MeasurableSet s) :
    ∃ t : Set (ℕ → α), MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap
      (fun x ↦ (shift α)^[k] x 0) (inferInstance : MeasurableSpace α)] t ∧ s =ᵐ[μ] t :=
  ⟨s, by rwa [iSup_comap_shift_iterate_apply_zero], by rfl⟩

/-- **Check.** The fair Bernoulli shift has entropy `log 2`: the coordinate label is a one-sided
generator of rate `log 2`. -/
theorem measureEntropy_fairBernoulli :
    measureEntropy fairBernoulli (shift Bool) = ENNReal.ofReal (log 2) := by
  rw [measureEntropy_eq_partitionEntropyRate_of_generator
    (Measure.ergodic_shift_infinitePi_const fairBit).toMeasurePreserving measurable_coordZero
    (countablePartitionEntropy_ne_top _ _)
    (by rw [show coordZero = fun x ↦ x 0 from funext coordZero_apply]
        exact eval_zero_generator_shift fairBernoulli),
    partitionEntropyRate_fairBernoulli]

/-! ### The two-sided shift of a Dirac law -/

/-- **Check.** For the i.i.d. law of a Dirac mass, the coordinate label `x ↦ x 0` is a one-sided
generator of the two-sided shift: every measurable set agrees almost everywhere with `∅` or
`univ`. -/
theorem eval_zero_generator_infinitePi_dirac (a : α) (s : Set (ℤ → α)) (hs : MeasurableSet s) :
    ∃ t : Set (ℤ → α), MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap
      (fun x ↦ (SymbolicDynamics.FullShift.shift (1 : ℤ))^[k] x 0)
        (inferInstance : MeasurableSpace α)] t ∧
      s =ᵐ[Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a] t := by
  rw [Measure.infinitePi_dirac]
  by_cases ha : (fun _ ↦ a) ∈ s
  · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
    rw [ae_eq_univ, Measure.dirac_apply' _ hs.compl]
    simp [ha]
  · refine ⟨∅, MeasurableSpace.measurableSet_empty _, ?_⟩
    rw [ae_eq_empty, Measure.dirac_apply' _ hs]
    simp [ha]

/-- **Check.** The two-sided shift of the i.i.d. law of a Dirac mass has entropy `0`. -/
theorem measureEntropy_shift_infinitePi_dirac (a : α) :
    measureEntropy (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) = 0 := by
  rw [Measure.infinitePi_dirac]
  exact measureEntropy_dirac _ _

/-- **Check.** For a countable alphabet, the Kolmogorov–Sinai theorem applied to the one-sided
generator `x ↦ x 0` of the two-sided shift of the i.i.d. law of a Dirac mass gives entropy
rate `0`. -/
theorem partitionEntropyRate_shift_infinitePi_dirac [Countable α] [MeasurableSingletonClass α]
    (a : α) :
    partitionEntropyRate (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) (fun x ↦ x 0) = 0 := by
  have hH : countablePartitionEntropy (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a)
      (fun x : ℤ → α ↦ x 0) ≠ ∞ := by
    simp [countablePartitionEntropy_dirac]
  rw [← measureEntropy_eq_partitionEntropyRate_of_generator
    (SymbolicDynamics.FullShift.measurePreserving_shift (Measure.dirac a) 1)
    (measurable_pi_apply 0) hH
    (eval_zero_generator_infinitePi_dirac a), measureEntropy_shift_infinitePi_dirac]

end TauCeti.MeasureEntropyExamples
