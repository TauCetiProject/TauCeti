/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.Cycle

/-!
# Examples: the three-cycle

Worked values for the deterministic cycle `0 → 1 → 2 → 0`, that is
`TauCeti.Probability.cycleKernel 3`.

Started at `0`, almost surely the visits to `0` occur at the times `0, 3, 6, …` and the visits to
`2` at the times `2, 5, 8, …`. Every return gap to `0` is `3`, which is also the first positive
return time, and every excursion from `0` is the word `(1, 2)`, of length `2`. The return gap is
the excursion length plus one, for the step back to `0`: a convention identifying the gap with the
excursion length would give `2` instead of `3`.

The uniform law is invariant but does not satisfy detailed balance: under it the flux from `0` to
`1` is `1 / 3`, while the flux from `1` back to `0` is `0`. Indeed only the zero measure satisfies
detailed balance for the three-cycle, whereas the two-cycle, which is an involution, satisfies it
for the uniform law. Invariance and detailed balance are different conditions.

Every function has regenerative variance `0` for the three-cycle, constant or not.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §§1.5 and 1.9.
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
      HasLaw (fun ω : ℕ → Fin 3 ↦ Function.hittingAfter ω {0} 1) (Measure.dirac 3)
        (markovChainLaw (Measure.dirac 0) (cycleKernel 3)) := by
  refine ⟨hasLaw_returnGap_cycleKernel 3 0 0 j, ?_⟩
  simpa using hasLaw_hittingAfter_one_cycleKernel 3 0 0

/-! ### Stationarity without detailed balance -/

-- The uniform law is invariant for the three-cycle.
example : (cycleKernel 3).Invariant (uniformOn (Set.univ : Set (Fin 3))) :=
  cycleKernel_invariant_uniformOn 3

-- Under the uniform law the flux from `0` to `1` is `1 / 3`, while the flux back is `0`.
example : uniformOn (Set.univ : Set (Fin 3)) {0} * cycleKernel 3 0 {1} = 3⁻¹ ∧
    uniformOn (Set.univ : Set (Fin 3)) {1} * cycleKernel 3 1 {0} = 0 := by
  simp [uniformOn_univ]

-- So the uniform law is not reversible for the three-cycle.
example : ¬ (cycleKernel 3).IsReversible (uniformOn (Set.univ : Set (Fin 3))) := by
  simp

-- In fact only the zero measure is reversible for the three-cycle.
example (π : Measure (Fin 3)) : (cycleKernel 3).IsReversible π ↔ π = 0 :=
  cycleKernel_isReversible_iff_eq_zero 3 (by norm_num) π

-- The two-cycle is reversible for the uniform law.
example : (cycleKernel 2).IsReversible (uniformOn (Set.univ : Set (Fin 2))) := by
  simp

/-! ### The regenerative variance -/

-- The indicator of `0` is not constant, but its regenerative variance vanishes.
example (x : Fin 3) :
    (cycleKernel 3).regenerativeVariance (uniformOn Set.univ)
      (({0} : Set (Fin 3)).indicator 1) x = 0 :=
  regenerativeVariance_cycleKernel 3 _ x

end TauCeti.Examples.CycleChain
