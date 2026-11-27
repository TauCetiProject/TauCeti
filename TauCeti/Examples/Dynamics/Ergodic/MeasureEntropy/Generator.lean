/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Worked example: generators of Bernoulli shifts

Checks for the Kolmogorov–Sinai theorem for one-sided generators
(`TauCeti.measureEntropy_eq_partitionEntropyRate_of_generator`):

* On one-sided paths `ℕ → Bool`, the coordinate label `x ↦ x 0` is a one-sided generator of the
  shift for every measure: the labels `x ↦ x k` generate the product σ-algebra exactly. Hence the
  fair Bernoulli shift has entropy exactly `log 2`.
* For a Dirac law `p = δ_a`, the two-sided shift on `ℤ → α` with the i.i.d. law of `p` is a point
  modulo null sets: the law is the Dirac mass at the constant path, every measurable set agrees
  with `∅` or `univ` almost everywhere, and the coordinate label is a one-sided generator. The
  system has entropy `0`, and so has the generator's rate.
-/

public section

open MeasureTheory Real TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The labels `x ↦ x k` of the shifted coordinate label are the coordinates. -/
theorem coordZero_shift_iterate (k : ℕ) (x : ℕ → Bool) :
    coordZero ((shift Bool)^[k] x) = x k := by
  have h := congrFun (congrFun (iteratedPartitionLabel_shift_coordZero (k + 1)) x)
    (Fin.last k)
  rwa [iteratedPartitionLabel_apply] at h

/-- **Check.** On one-sided paths the coordinate label is a one-sided generator of the shift, for
every measure: the shifted labels generate the product σ-algebra. -/
theorem coordZero_isGenerator (μ : Measure (ℕ → Bool)) (s : Set (ℕ → Bool))
    (hs : MeasurableSet s) :
    ∃ t : Set (ℕ → Bool), MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap
      (fun x ↦ coordZero ((shift Bool)^[k] x)) (inferInstance : MeasurableSpace Bool)] t ∧
      s =ᵐ[μ] t := by
  refine ⟨s, ?_, Filter.Eventually.of_forall fun _ ↦ Iff.rfl⟩
  refine (iSup_le fun k ↦ le_iSup_of_le k ?_ : MeasurableSpace.pi ≤ _) s hs
  rw [show (fun x ↦ coordZero ((shift Bool)^[k] x)) = fun x ↦ x k from
    funext (coordZero_shift_iterate k)]

/-- **Check.** The fair Bernoulli shift has entropy `log 2`: the coordinate label is a one-sided
generator of rate `log 2`. -/
theorem measureEntropy_fairBernoulli :
    measureEntropy fairBernoulli (shift Bool) = ENNReal.ofReal (log 2) := by
  rw [measureEntropy_eq_partitionEntropyRate_of_generator
    (Measure.ergodic_shift_infinitePi_const fairBit).toMeasurePreserving measurable_coordZero
    (countablePartitionEntropy_ne_top _ _) (coordZero_isGenerator fairBernoulli),
    partitionEntropyRate_fairBernoulli]

/-! ### The two-sided shift of a Dirac law -/

variable {α : Type*} [MeasurableSpace α]

/-- The i.i.d. law of a Dirac mass is the Dirac mass at the constant path. -/
theorem infinitePi_dirac_const (a : α) :
    Measure.infinitePi (fun _ : ℤ ↦ Measure.dirac a) = Measure.dirac fun _ ↦ a :=
  Measure.infinitePi_dirac _

/-- The two-sided shift preserves the i.i.d. law of a Dirac mass. -/
theorem measurePreserving_shift_infinitePi_dirac (a : α) :
    MeasurePreserving (SymbolicDynamics.FullShift.shift (1 : ℤ))
      (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a)
      (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a) := by
  have hm : Measurable (SymbolicDynamics.FullShift.shift (1 : ℤ) : (ℤ → α) → ℤ → α) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  refine ⟨hm, ?_⟩
  rw [infinitePi_dirac_const, Measure.map_dirac' hm]
  rfl

/-- **Check.** For the i.i.d. law of a Dirac mass, the coordinate label `x ↦ x 0` is a one-sided
generator of the two-sided shift: every measurable set agrees almost everywhere with `∅` or
`univ`. -/
theorem coordZero_isGenerator_infinitePi_dirac (a : α) (s : Set (ℤ → α)) (hs : MeasurableSet s) :
    ∃ t : Set (ℤ → α), MeasurableSet[⨆ k : ℕ, MeasurableSpace.comap
      (fun x ↦ (SymbolicDynamics.FullShift.shift (1 : ℤ))^[k] x 0)
        (inferInstance : MeasurableSpace α)] t ∧
      s =ᵐ[Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a] t := by
  rw [infinitePi_dirac_const]
  have hbot : (⊥ : MeasurableSpace (ℤ → α)) ≤ ⨆ k : ℕ, MeasurableSpace.comap
      (fun x ↦ (SymbolicDynamics.FullShift.shift (1 : ℤ))^[k] x 0)
        (inferInstance : MeasurableSpace α) := bot_le
  by_cases ha : (fun _ ↦ a) ∈ s
  · refine ⟨Set.univ, hbot _ (MeasurableSpace.measurableSet_bot_iff.2 (.inr rfl)), ?_⟩
    rw [ae_eq_univ, Measure.dirac_apply' _ hs.compl]
    simp [ha]
  · refine ⟨∅, hbot _ (MeasurableSpace.measurableSet_bot_iff.2 (.inl rfl)), ?_⟩
    rw [ae_eq_empty, Measure.dirac_apply' _ hs]
    simp [ha]

/-- **Check.** The two-sided shift of the i.i.d. law of a Dirac mass has entropy `0`. -/
theorem measureEntropy_shift_infinitePi_dirac (a : α) :
    measureEntropy (Measure.infinitePi fun _ : ℤ ↦ Measure.dirac a)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) = 0 := by
  rw [infinitePi_dirac_const]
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
    (measurePreserving_shift_infinitePi_dirac a) (measurable_pi_apply 0) hH
    (coordZero_isGenerator_infinitePi_dirac a), measureEntropy_shift_infinitePi_dirac]

end TauCeti.MeasureEntropyExamples
