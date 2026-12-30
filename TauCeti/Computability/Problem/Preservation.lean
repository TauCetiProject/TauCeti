/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal

/-!
# Preservation of downward-closed classes and `ω`-model separations

A collection `C : Set (Set ℕ)` of sets of naturals is typically closed downward under Turing
reducibility (for instance, the sets avoiding a fixed cone, the sets low over a fixed oracle, or
the sets not of PA degree over `∅`). An instance–solution problem `P` **admits preservation of
`C`** (`Problem.AdmitsPreservation P C`) when every `A ∈ C` and every `A`-computable instance `X`
of `P` admit a solution `Y` to `X` such that the join `Y ⊕ A` still lies in `C`.

Preservation transfers downward along computable reducibility when `C` is downward closed, and it
unifies cone avoidance and low solutions as families of preservation properties. Combined with the
dovetailing construction of countable Turing ideals
(`TauCeti.SecondOrderArithmetic.exists_isTuringIdeal_mem_subset`), it yields the general `ω`-model
separation theorem: if `C` is downward closed, `Q` admits preservation of `C`, and `P` does not,
then there is a countable Turing ideal `S ⊆ C` modelling `Q` and not `P`, so `P ≰_ω Q` (and hence
`P ≰_c Q`).

## Main definitions

* `TauCeti.ReverseMathematics.Problem.AdmitsPreservation`: `P` admits preservation of a class
  `C : Set (Set ℕ)`.

## Main results

* `TauCeti.ReverseMathematics.Problem.AdmitsPreservation.of_computableReducible`: preservation of
  a Turing-downward-closed class transfers downward along `≤_c`.
* `TauCeti.ReverseMathematics.Problem.admitsConeAvoidance_iff_forall_admitsPreservation`,
  `TauCeti.ReverseMathematics.Problem.admitsLowSolutions_iff_forall_admitsPreservation`:
  characterizations of cone avoidance and low solutions via preservation.
* `TauCeti.ReverseMathematics.exists_isTuringIdeal_mem_subset_of_admitsPreservation`: any
  `A₀ ∈ C` lies in a countable Turing ideal `S ⊆ C` modelling `Q`.
* `TauCeti.ReverseMathematics.exists_isTuringIdeal_modelsProblem_not_modelsProblem`: the general
  `ω`-model separation theorem.
* `TauCeti.ReverseMathematics.not_omegaModelReducible_of_admitsPreservation`,
  `TauCeti.ReverseMathematics.not_computableReducible_of_admitsPreservation`: `P ≰_ω Q` and
  `P ≰_c Q` from preservation of a downward-closed class.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Definition 3.6.11 and Theorem 4.6.13.
-/

public section

open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

namespace Problem

/-- `P` **admits preservation of `C`** when, for every `A ∈ C` and every `A`-computable instance
`X` of `P`, there is a solution `Y` to `X` such that the parity join `Y ⊕ A` belongs to `C`. -/
def AdmitsPreservation (P : Problem) (C : Set (Set ℕ)) : Prop :=
  ∀ A ∈ C, ∀ X ∈ P.instances, X.oracle ≤ᵀ A.oracle →
    ∃ Y ∈ P.solutions X, Y.join A ∈ C

/-- Unfolding characterization of `Problem.AdmitsPreservation`. -/
theorem admitsPreservation_iff {P : Problem} {C : Set (Set ℕ)} :
    P.AdmitsPreservation C ↔
      ∀ A ∈ C, ∀ X ∈ P.instances, X.oracle ≤ᵀ A.oracle →
        ∃ Y ∈ P.solutions X, Y.join A ∈ C :=
  Iff.rfl

/-- Preservation of a Turing-downward-closed class transfers downward along computable
reducibility. -/
theorem AdmitsPreservation.of_computableReducible {P Q : Problem} {C : Set (Set ℕ)}
    (hPQ : P ≤_c Q)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) : P.AdmitsPreservation C := by
  intro A hA X hX hXA
  obtain ⟨X', hX', hX'A, hback⟩ := hPQ.exists_instance_of_turingReducible hX hXA
  obtain ⟨Y', hY', hY'C⟩ := hQ A hA X' hX' hX'A
  obtain ⟨Y, hY, hYA⟩ := hback Y' hY'
  exact ⟨Y, hY, hdown hY'C hYA⟩

/-- A problem admits cone avoidance exactly when it preserves the complement of every upper cone
`{X | ¬ C ≤ᵀ X}`. -/
theorem admitsConeAvoidance_iff_forall_admitsPreservation {P : Problem} :
    P.AdmitsConeAvoidance ↔ ∀ C : Set ℕ, P.AdmitsPreservation {X | ¬ C.oracle ≤ᵀ X.oracle} := by
  simp only [admitsConeAvoidance_iff, admitsPreservation_iff, Set.mem_ofPred_eq]
  exact ⟨fun h C A hCA X hX hXA => h A C X hCA hX hXA,
    fun h A C X hCA hX hXA => h C A hCA X hX hXA⟩

/-- A problem admits low solutions exactly when it preserves every jump-bounded class
`{X | X' ≤ᵀ A'}`. -/
theorem admitsLowSolutions_iff_forall_admitsPreservation {P : Problem} :
    P.AdmitsLowSolutions ↔
      ∀ A : Set ℕ, P.AdmitsPreservation {X | X.jump.oracle ≤ᵀ A.jump.oracle} := by
  simp only [admitsLowSolutions_iff, admitsPreservation_iff, Set.mem_ofPred_eq]
  constructor
  · intro h A B hBA X hX hXB
    obtain ⟨Y, hY, hYB⟩ := h B X hX hXB
    exact ⟨Y, hY, hYB.trans hBA⟩
  · intro h A X hX hXA
    exact h A A (TuringReducible.refl _) X hX hXA

end Problem

/-- If `C` is downward closed under Turing reducibility and `Q` admits preservation of `C`, then
every `A₀ ∈ C` lies in a countable Turing ideal `S ⊆ C` modelling `Q`. -/
theorem exists_isTuringIdeal_mem_subset_of_admitsPreservation {C : Set (Set ℕ)} {Q : Problem}
    {A₀ : Set ℕ} (hA₀ : A₀ ∈ C)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → X.oracle ≤ᵀ Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) :
    ∃ S : Set (Set ℕ), IsTuringIdeal S ∧ S.Countable ∧ A₀ ∈ S ∧ S ⊆ C ∧ ModelsProblem S Q :=
  exists_isTuringIdeal_mem_subset hA₀ hdown fun _ _ hA hX hXA => hQ _ hA _ hX hXA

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
    exists_isTuringIdeal_mem_subset_of_admitsPreservation hA₀ hdown hQ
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

end TauCeti.ReverseMathematics
