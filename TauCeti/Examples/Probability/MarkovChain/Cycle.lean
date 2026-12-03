/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Examples: visits, return gaps and excursions of the three-cycle

Worked values for the deterministic cycle `0 → 1 → 2 → 0`, that is
`TauCeti.Probability.cycleKernel 3`, started at `0`. Almost surely the visits to `0` occur at the
times `0, 3, 6, …` and the visits to `2` at the times `2, 5, 8, …`. Every return gap to `0` is `3`,
which is also the first positive return time, and every excursion from `0` is the word `(1, 2)`,
of length `2`. The return gap is the excursion length plus one, for the step back to `0`: a
convention identifying the gap with the excursion length would give `2` instead of `3`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.5.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace TauCeti.Examples.CycleChain

-- Started at `0`, the visits to `0` occur at the multiples of `3`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (cycleKernel 3),
    ∀ j : ℕ, successiveVisit (fun k ω => ω k) 0 j ω = ((3 * j : ℕ) : WithTop ℕ) := by
  simpa using ae_successiveVisit_cycleKernel 3 0 0

-- Started at `0`, the visits to `2` occur at the times `2 + 3 * j`.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (cycleKernel 3),
    ∀ j : ℕ, successiveVisit (fun k ω => ω k) 2 j ω = ((2 + 3 * j : ℕ) : WithTop ℕ) := by
  simpa using ae_successiveVisit_cycleKernel 3 0 2

-- Every return gap to `0` is `3`, every excursion from `0` is the word `(1, 2)` of length `2`,
-- and the gap exceeds the excursion length by one.
example : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (cycleKernel 3),
    ∀ j : ℕ, returnGap (fun k ω => ω k) 0 j ω = 3 ∧ excursion ω 0 j = [1, 2] ∧
      (excursion ω 0 j).length = 2 := by
  filter_upwards [ae_returnGap_cycleKernel 3 0 0, ae_excursion_cycleKernel 3 0 0] with ω hgap hexc j
  rw [hgap, hexc]
  exact ⟨rfl, by decide, rfl⟩

-- Each return gap to `0` has the law of the first positive return time to `0`, the point mass
-- at `3`.
example (j : ℕ) :
    HasLaw (returnGap (fun k (ω : ℕ → Fin 3) => ω k) 0 j) (Measure.dirac 3)
        (markovChainLaw (Measure.dirac 0) (cycleKernel 3)) ∧
      HasLaw (hittingAfter (fun k (ω : ℕ → Fin 3) => ω k) {0} 1) (Measure.dirac 3)
        (markovChainLaw (Measure.dirac 0) (cycleKernel 3)) := by
  refine ⟨hasLaw_returnGap_cycleKernel 3 0 0 j, ?_⟩
  simpa using hasLaw_hittingAfter_one_cycleKernel 3 0 0

end TauCeti.Examples.CycleChain
