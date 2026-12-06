/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.StrongStationaryTime

/-!
# Examples: strong stationary times

Worked cases of `TauCeti.Probability.IsStrongStationaryTime` for the coordinate process of the
Markov-chain path law, with its history filtration.

* The chain whose rows all equal a probability measure `π` has the strong stationary time `1`, so
  for `π` charging every state its separation distance after one step is `0`, from every state.
* The time `0` is a strong stationary time for the chain started at `x` only when `π` is the point
  mass at `x`: on `Bool` with the uniform law it is not one.
* Positivity of `π` cannot be dropped from the separation bound: for the kernel sending both
  states of `Bool` to `true`, the point mass `π` at `true` and the chain started at `true`, the
  time `0` is a strong stationary time, so its tail vanishes, while the state `false` of
  `π`-mass `0` makes the separation distance `1` at every time.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Section 6.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace TauCeti.Examples.StrongStationaryTime

/-! ### The chain whose rows all equal `π` -/

-- One step of the chain with rows `π` already reaches `π`, in separation distance.
example {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] (π : Measure S)
    [IsProbabilityMeasure π] (hpos : ∀ y, π.real {y} ≠ 0) (x : S) :
    (Kernel.const S π).sepDist π x 1 ≤ 0 := by
  have hX := isMarkovChain_markovChainLaw (Measure.dirac x) (Kernel.const S π)
  have hπ : (Kernel.const S π).Invariant π := by
    simp [Kernel.Invariant]
  have h0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (Kernel.const S π), ω 0 = x :=
    markovChainLaw_dirac_ae_apply_zero _ x
  simpa using hX.isStrongStationaryTime_one.sepDist_le hX h0 hπ hpos 1

/-! ### The time `0` -/

-- Started at `true`, the time `0` is not a strong stationary time for the uniform law on `Bool`,
-- whatever the kernel.
example (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    ¬ IsStrongStationaryTime Filtration.piLE (fun n (ω : ℕ → Bool) => ω n)
      (uniformOn Set.univ) (fun _ => 0) (markovChainLaw (Measure.dirac true) κ) := by
  intro h
  have h' := (isStrongStationaryTime_const_iff 0 (measurable_pi_apply 0)).1 h
  rw [markovChainLaw_map_eval_zero, measure_univ, one_smul] at h'
  have h'' : Measure.dirac true {false} = uniformOn Set.univ {false} := by rw [h']
  rw [uniformOn_univ] at h''
  simp at h''
  exact ENNReal.inv_ne_zero.2 (by simp) h''.symm

/-! ### Positivity of `π` -/

-- The kernel sending both states to `true`, the point mass `π` at `true`, and the chain started
-- at `true`: the time `0` is a strong stationary time with vanishing tail, while the separation
-- distance is `1`.
example (t : ℕ) :
    IsStrongStationaryTime Filtration.piLE (fun n (ω : ℕ → Bool) => ω n) (Measure.dirac true)
        (fun _ => 0) (markovChainLaw (Measure.dirac true) (Kernel.const Bool (Measure.dirac true)))
      ∧ (markovChainLaw (Measure.dirac true) (Kernel.const Bool (Measure.dirac true))).real
          {ω | (t : WithTop ℕ) < (fun _ => (0 : WithTop ℕ)) ω} = 0
      ∧ (Kernel.const Bool (Measure.dirac true)).sepDist (Measure.dirac true) true t = 1 := by
  refine ⟨(isStrongStationaryTime_const_iff 0 (measurable_pi_apply 0)).2 ?_, by simp,
    Kernel.sepDist_eq_one_of_measureReal_eq_zero (y := false) (by simp)⟩
  rw [markovChainLaw_map_eval_zero, measure_univ, one_smul]

end TauCeti.Examples.StrongStationaryTime
