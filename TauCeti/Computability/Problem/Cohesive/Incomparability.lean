/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Cohesive.JockuschStephan
public import TauCeti.Computability.Problem.Preservation
import TauCeti.Computability.Problem.WeakKonigLemma

/-!
# Incomparability of weak König's lemma and cohesiveness

This file establishes full `ω`-model and computable incomparability between `Problem.wkl` and
`Problem.coh`:

* `COH ≰_ω WKL` (and hence `COH ≰_c WKL`): `Problem.wkl` admits low solutions
  (`Problem.wkl_admitsLowSolutions`) while `Problem.coh` does not
  (`Problem.coh_not_admitsLowSolutions`), and `≤_ω` transfers low solutions downward
  (`OmegaModelReducible.admitsLowSolutions`).
* `WKL ≰_ω COH` (and hence `WKL ≰_c COH`): starting from any set `A` that is not of PA degree
  over `∅`, `exists_isPAOver_jump_join_not_isPAOver` (in
  `TauCeti.SecondOrderArithmetic.OmegaModels.PA`) produces a set `X` such that `(X ⊕ A)'` has PA
  degree over `A'` while `X ⊕ A` is still not of PA degree over `∅`. By the Jockusch–Stephan
  characterization, `COH` therefore preserves `{X | ¬ IsPAOver X ∅}`, whereas `WKL` does not
  (`Problem.wkl_not_admitsPreservation_not_isPAOver` in
  `TauCeti.Computability.Problem.WeakKonigLemma`).
  The general `ω`-model separation theorem yields `WKL ≰_ω COH`.

## Main results

* `TauCeti.ReverseMathematics.not_coh_omegaModelReducible_wkl`,
  `TauCeti.ReverseMathematics.not_coh_computableReducible_wkl`: `COH ≰_ω WKL` and `COH ≰_c WKL`.
* `TauCeti.ReverseMathematics.Problem.coh_admitsPreservation_not_isPAOver`: `COH` preserves
  avoidance of PA degrees over `∅`.
* `TauCeti.ReverseMathematics.not_wkl_omegaModelReducible_coh`,
  `TauCeti.ReverseMathematics.not_wkl_computableReducible_coh`: `WKL ≰_ω COH` and `WKL ≰_c COH`.

## References

* C. G. Jockusch and F. Stephan, *A cohesive set which is not high*, Math. Log. Q. 39 (1993),
  515–530.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Corollaries 4.2.7, 4.5.6, and 4.6.15,
  Theorem 8.4.13, Corollary 8.4.14, and Proposition 8.6.3.
-/

public section

open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-! ### `COH ≰_ω WKL` -/

/-- Cohesiveness is not `ω`-model reducible to weak König's lemma: `WKL` admits low solutions,
`COH` does not, and `≤_ω` transfers low solutions downward. -/
theorem not_coh_omegaModelReducible_wkl : ¬ Problem.coh ≤_ω Problem.wkl :=
  fun h => Problem.coh_not_admitsLowSolutions (h.admitsLowSolutions Problem.wkl_admitsLowSolutions)

/-- Cohesiveness is not computably reducible to weak König's lemma. -/
theorem not_coh_computableReducible_wkl : ¬ Problem.coh ≤_c Problem.wkl :=
  fun h => not_coh_omegaModelReducible_wkl h.omegaModelReducible

/-! ### `WKL ≰_ω COH` -/

namespace Problem

/-- **PA avoidance of `COH`** (Dzhafarov–Mummert, Proposition 8.6.3): `COH` preserves the class of
sets that are not of PA degree over `∅`. -/
theorem coh_admitsPreservation_not_isPAOver :
    coh.AdmitsPreservation {X : Set ℕ | ¬ IsPAOver X ∅} := by
  refine admitsPreservation_iff.2 fun A hA R _ hRA => ?_
  obtain ⟨X, hPA, hnot⟩ := exists_isPAOver_jump_join_not_isPAOver hA
  obtain ⟨G, hG, hGred⟩ := exists_mem_solutions_coh_of_isPAOver_jump hPA hRA
    (hRA.trans Set.turingReducible_join_right)
  exact ⟨G, hG, fun hGPA =>
    hnot (hGPA.mono (Set.join_turingReducible hGred Set.turingReducible_join_right)
      (TuringReducible.refl _))⟩

end Problem

/-- Weak König's lemma is not `ω`-model reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.6.15 and Proposition 8.6.3). -/
theorem not_wkl_omegaModelReducible_coh : ¬ Problem.wkl ≤_ω Problem.coh :=
  not_omegaModelReducible_of_admitsPreservation (C := {X : Set ℕ | ¬ IsPAOver X ∅})
    (fun _ _ hY hle hX => hY (IsPAOver.mono hX hle (TuringReducible.refl _)))
    Problem.coh_admitsPreservation_not_isPAOver
    (Problem.wkl_not_admitsPreservation_not_isPAOver ∅)

/-- Weak König's lemma is not computably reducible to cohesiveness (Dzhafarov–Mummert,
Corollary 4.2.7). -/
theorem not_wkl_computableReducible_coh : ¬ Problem.wkl ≤_c Problem.coh :=
  fun h => not_wkl_omegaModelReducible_coh h.omegaModelReducible

end TauCeti.ReverseMathematics
