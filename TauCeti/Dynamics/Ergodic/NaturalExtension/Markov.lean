/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.TwoSidedShift
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# The two-sided stationary Markov shift

Let `κ` be a Markov kernel on a standard Borel space `S` with an invariant probability `π`. The
one-sided stationary chain law `markovChainLaw π κ` on `ℕ → S` is invariant under the one-sided
shift (`ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw`). Its natural
extension, read as two-sided paths through the measurable equivalence
`TauCeti.twoSidedPathHistory` (the general `TauCeti.twoSidedLaw`), is the two-sided stationary
chain law
`TauCeti.markovChainLawTwoSided hπ` on `ℤ → S`: a probability invariant under the two-sided shift
whose restriction to the times `0, 1, 2, …` is `markovChainLaw π κ`. It is the only such
probability (`TauCeti.eq_markovChainLawTwoSided`).

By construction `TauCeti.twoSidedPathHistory` carries the two-sided Markov law to the history law
of the one-sided Markov shift
(`TauCeti.measurePreserving_twoSidedPathHistory_markovChainLawTwoSided`): an everywhere-defined
measurable equivalence between the histories of the one-sided stationary Markov shift and the
two-sided Markov shift, preserving their laws.

## Main definitions

* `TauCeti.markovChainLawTwoSided hπ`: the two-sided stationary chain law.

## Main results

* `TauCeti.measurePreserving_twoSidedPathHistory_markovChainLawTwoSided`: the natural extension
  of the one-sided Markov shift is the two-sided Markov shift.
* `TauCeti.measurePreserving_shift_markovChainLawTwoSided`: the two-sided shift preserves the law.
* `TauCeti.map_restrictNat_markovChainLawTwoSided`: its restriction to `ℕ` is the one-sided law.
* `TauCeti.eq_markovChainLawTwoSided`: these two properties characterize it.
-/

public section

open MeasureTheory ProbabilityTheory SymbolicDynamics.FullShift TauCeti.Probability

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {π : Measure S}
  [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]

/-- The two-sided stationary Markov chain law of a Markov kernel `κ` with invariant probability
`π`: the two-sided law `TauCeti.twoSidedLaw` of the one-sided stationary chain law
`markovChainLaw π κ`, that is, its natural extension read on two-sided paths. -/
noncomputable def markovChainLawTwoSided (hπ : κ.Invariant π) : Measure (ℤ → S) :=
  twoSidedLaw hπ.measurePreserving_shift_markovChainLaw

theorem markovChainLawTwoSided_def (hπ : κ.Invariant π) :
    markovChainLawTwoSided hπ = twoSidedLaw hπ.measurePreserving_shift_markovChainLaw :=
  (rfl)

/-- **Check.** The equivalence `twoSidedPathHistory` between two-sided paths and histories of the
one-sided shift carries the two-sided Markov law to the history law of the one-sided stationary
Markov shift: the natural extension of the one-sided Markov shift is the two-sided Markov
shift. -/
theorem measurePreserving_twoSidedPathHistory_markovChainLawTwoSided (hπ : κ.Invariant π) :
    MeasurePreserving twoSidedPathHistory (markovChainLawTwoSided hπ)
      (naturalExtensionHistoryLaw hπ.measurePreserving_shift_markovChainLaw) :=
  measurePreserving_twoSidedPathHistory_twoSidedLaw _

/-- The two-sided Markov law is a probability. -/
instance isProbabilityMeasure_markovChainLawTwoSided (hπ : κ.Invariant π) :
    IsProbabilityMeasure (markovChainLawTwoSided hπ) :=
  isProbabilityMeasure_twoSidedLaw _

/-- The two-sided shift preserves the two-sided Markov law. -/
theorem measurePreserving_shift_markovChainLawTwoSided (hπ : κ.Invariant π) :
    MeasurePreserving (shift (1 : ℤ)) (markovChainLawTwoSided hπ) (markovChainLawTwoSided hπ) :=
  measurePreserving_shift_twoSidedLaw _

/-- The restriction of the two-sided Markov law to the times `0, 1, 2, …` is the one-sided
stationary chain law. -/
theorem map_restrictNat_markovChainLawTwoSided (hπ : κ.Invariant π) :
    (markovChainLawTwoSided hπ).map (restrictNat 0) = markovChainLaw π κ :=
  map_restrictNat_twoSidedLaw _

/-- **Uniqueness of the two-sided Markov law.** A measure on two-sided paths invariant under the
two-sided shift, whose restriction to the times `0, 1, 2, …` is the one-sided stationary chain
law, is the two-sided Markov law. -/
theorem eq_markovChainLawTwoSided (hπ : κ.Invariant π) {ν : Measure (ℤ → S)}
    (hν : MeasurePreserving (shift (1 : ℤ)) ν ν) (h₀ : ν.map (restrictNat 0) = markovChainLaw π κ) :
    ν = markovChainLawTwoSided hπ :=
  eq_twoSidedLaw _ hν h₀

end TauCeti
