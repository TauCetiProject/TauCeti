/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility

/-!
# Preservation of downward-closed classes and `ω`-model separations

A collection `C : Set (Set ℕ)` of sets of naturals is typically closed downward under Turing
reducibility (for instance, the sets avoiding a fixed cone, the sets low over a fixed oracle, or
the sets not of PA degree over `∅`). An instance–solution problem `P` **admits preservation of `C`**
(`Problem.AdmitsPreservation P C`, defined in `TauCeti.Computability.Problem.Basic`) when every
`A ∈ C` and every `A`-computable instance `X` of `P` admit a solution `Y` to `X` such that the
join `Y ⊕ A` still lies in `C`.

Preservation transfers downward along `ω`-model reducibility (and hence computable reducibility)
when `C` is downward closed; in particular, `AdmitsLowSolutions` and `AdmitsConeAvoidance` transfer
downward along `≤_ω`. Combined with the dovetailing construction of countable Turing ideals
(`TauCeti.SecondOrderArithmetic.exists_isTuringIdeal_mem_subset`), it yields the general `ω`-model
separation theorem: if `C` is downward closed, `Q` admits preservation of `C`, and `P` does not,
then there is a countable Turing ideal `S ⊆ C` modelling `Q` and not `P`, so `P ≰_ω Q` (and hence
`P ≰_c Q`).

## Main results

* `TauCeti.ReverseMathematics.exists_isTuringIdeal_modelsProblem_not_modelsProblem`: the general
  `ω`-model separation theorem.
* `TauCeti.ReverseMathematics.not_omegaModelReducible_of_admitsPreservation`,
  `TauCeti.ReverseMathematics.not_computableReducible_of_admitsPreservation`: `P ≰_ω Q` and
  `P ≰_c Q` from preservation of a downward-closed class.
* `TauCeti.ReverseMathematics.Problem.AdmitsPreservation.of_omegaModelReducible`,
  `TauCeti.ReverseMathematics.Problem.AdmitsPreservation.of_computableReducible`: preservation of
  a Turing-downward-closed class transfers downward along `≤_ω` and `≤_c`.
* `TauCeti.ReverseMathematics.OmegaModelReducible.admitsLowSolutions`,
  `TauCeti.ReverseMathematics.OmegaModelReducible.admitsConeAvoidance`: `≤_ω` preserves admitting
  low solutions and cone avoidance downward.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Definition 3.6.11 and Theorem 4.6.13.
-/

public section

open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-- **General `ω`-model separation theorem** (Dzhafarov–Mummert, Theorem 4.6.13): if `C` is
downward closed under Turing reducibility, `Q` admits preservation of `C`, and `P` does not, then
there is a countable Turing ideal `S ⊆ C` satisfying `Q` and failing `P`. -/
theorem exists_isTuringIdeal_modelsProblem_not_modelsProblem {P Q : Problem} {C : Set (Set ℕ)}
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) (hP : ¬ P.AdmitsPreservation C) :
    ∃ S : Set (Set ℕ), IsTuringIdeal S ∧ S.Countable ∧ S ⊆ C ∧
      ModelsProblem S Q ∧ ¬ ModelsProblem S P := by
  rw [Problem.admitsPreservation_iff] at hP
  push Not at hP
  obtain ⟨A₀, hA₀, X, hX, hXA₀, hno⟩ := hP
  obtain ⟨S, hTI, hcnt, hA₀S, hSC, hQS⟩ :=
    exists_isTuringIdeal_mem_subset (P := Q) hA₀ hdown hQ
  refine ⟨S, hTI, hcnt, hSC, hQS, fun hPS => ?_⟩
  obtain ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 hPS X hX (hTI.mem_of_turingReducible hA₀S hXA₀)
  exact hno Y hY (hSC (hTI.join_mem hYS hA₀S))

/-- If `C` is downward closed under Turing reducibility, `Q` admits preservation of `C`, and `P`
does not, then `P` is not `ω`-model reducible to `Q`. -/
theorem not_omegaModelReducible_of_admitsPreservation {P Q : Problem} {C : Set (Set ℕ)}
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) (hP : ¬ P.AdmitsPreservation C) :
    ¬ P ≤_ω Q := by
  obtain ⟨S, hTI, -, -, hQS, hnotPS⟩ :=
    exists_isTuringIdeal_modelsProblem_not_modelsProblem hdown hQ hP
  exact fun hred => hnotPS (omegaModelReducible_iff.1 hred S hTI hQS)

/-- If `C` is downward closed under Turing reducibility, `Q` admits preservation of `C`, and `P`
does not, then `P` is not computably reducible to `Q`. -/
theorem not_computableReducible_of_admitsPreservation {P Q : Problem} {C : Set (Set ℕ)}
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) (hP : ¬ P.AdmitsPreservation C) :
    ¬ P ≤_c Q :=
  fun hred => not_omegaModelReducible_of_admitsPreservation hdown hQ hP hred.omegaModelReducible

namespace Problem

/-- Preservation of a Turing-downward-closed class transfers downward along `ω`-model
reducibility. -/
theorem AdmitsPreservation.of_omegaModelReducible {P Q : Problem} {C : Set (Set ℕ)}
    (hPQ : P ≤_ω Q)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) : P.AdmitsPreservation C :=
  by_contra fun hP => not_omegaModelReducible_of_admitsPreservation hdown hQ hP hPQ

/-- Preservation of a Turing-downward-closed class transfers downward along computable
reducibility. -/
theorem AdmitsPreservation.of_computableReducible {P Q : Problem} {C : Set (Set ℕ)}
    (hPQ : P ≤_c Q)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) : P.AdmitsPreservation C :=
  AdmitsPreservation.of_omegaModelReducible hPQ.omegaModelReducible hdown hQ

end Problem

/-- `ω`-model reducibility preserves admitting low solutions downward. -/
theorem OmegaModelReducible.admitsLowSolutions {P Q : Problem} (h : P ≤_ω Q)
    (hQ : Q.AdmitsLowSolutions) : P.AdmitsLowSolutions :=
  Problem.admitsLowSolutions_iff_forall_admitsPreservation.2 fun g =>
    Problem.AdmitsPreservation.of_omegaModelReducible h
      (fun _ _ hY hle => (Set.turingReducible_jump_jump hle).trans hY)
      (Problem.admitsLowSolutions_iff_forall_admitsPreservation.1 hQ g)

/-- `ω`-model reducibility preserves admitting cone avoidance downward. -/
theorem OmegaModelReducible.admitsConeAvoidance {P Q : Problem} (h : P ≤_ω Q)
    (hQ : Q.AdmitsConeAvoidance) : P.AdmitsConeAvoidance :=
  Problem.admitsConeAvoidance_iff_forall_admitsPreservation.2 fun C =>
    Problem.AdmitsPreservation.of_omegaModelReducible h
      (fun _ _ hY hle hC => hY (hC.trans hle))
      (Problem.admitsConeAvoidance_iff_forall_admitsPreservation.1 hQ C)

end TauCeti.ReverseMathematics
