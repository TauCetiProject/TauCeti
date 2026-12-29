/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal

/-!
# Preservation of classes and `ω`-model separation

A problem `P` **admits preservation** of a collection `C : Set (Set ℕ)` when, for every `A ∈ C`
and every `A`-computable instance `X` of `P`, there is a solution `Y` to `X` such that the parity
join `Y ⊕ A` still lies in `C`. Both cone avoidance and admitting low solutions are instances of
class preservation, quantified over all cones `{A | ¬ C ≤_T A}` and all jump bounds
`{A | A' ≤_T g}`, respectively.

When `C` is downward closed under Turing reducibility, preservation is preserved downward by
computable reducibility. Moreover, the dovetailing construction
`TauCeti.SecondOrderArithmetic.exists_isTuringIdeal_mem_subset` yields the general `ω`-model
separation theorem: if `Q` admits preservation of `C` while `P` does not, then some countable
Turing ideal `S ⊆ C` satisfies `Q` and fails `P`, and hence `¬ P ≤_ω Q`.

## Main definitions

* `TauCeti.ReverseMathematics.Problem.AdmitsPreservation`: every `A`-computable instance (for
  `A ∈ C`) has a solution `Y` with `Y ⊕ A ∈ C`.

## Main results

* `TauCeti.ReverseMathematics.Problem.AdmitsComputableSolutions.admitsPreservation`: problems
  with computable solutions preserve every Turing-downward-closed class.
* `TauCeti.ReverseMathematics.Problem.admitsConeAvoidance_iff_forall_admitsPreservation`: cone
  avoidance is preservation of every class `{A | ¬ C ≤_T A}`.
* `TauCeti.ReverseMathematics.Problem.admitsLowSolutions_iff_forall_admitsPreservation`: admitting
  low solutions is preservation of every class `{A | A' ≤_T g}`.
* `TauCeti.ReverseMathematics.ComputableReducible.admitsPreservation`: computable reducibility
  preserves preservation downward for Turing-downward-closed classes.
* `TauCeti.ReverseMathematics.OmegaModelReducible.admitsPreservation`: `ω`-model reducibility
  preserves preservation downward for Turing-downward-closed classes.
* `TauCeti.ReverseMathematics.exists_isTuringIdeal_modelsProblem_not_modelsProblem`,
  `TauCeti.ReverseMathematics.not_omegaModelReducible_of_admitsPreservation`: general `ω`-model
  separation theorem.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Definition 3.6.11 and Theorem 4.6.13.
-/

public section

open TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

namespace Problem

/-- `P` **admits preservation** of `C : Set (Set ℕ)` when, for every `A ∈ C` and every
`A`-computable instance `X` of `P`, there is a solution `Y` to `X` with `Y ⊕ A ∈ C`. -/
def AdmitsPreservation (P : Problem) (C : Set (Set ℕ)) : Prop :=
  ∀ A ∈ C, ∀ X ∈ P.instances, TuringReducible X.oracle A.oracle →
    ∃ Y ∈ P.solutions X, Y.join A ∈ C

/-- Unfolding characterization of `AdmitsPreservation`. -/
theorem admitsPreservation_iff {P : Problem} {C : Set (Set ℕ)} :
    P.AdmitsPreservation C ↔
      ∀ A ∈ C, ∀ X ∈ P.instances, TuringReducible X.oracle A.oracle →
        ∃ Y ∈ P.solutions X, Y.join A ∈ C :=
  Iff.rfl

/-- A problem with computable solutions preserves every class downward closed under Turing
reducibility. -/
theorem AdmitsComputableSolutions.admitsPreservation {P : Problem} {C : Set (Set ℕ)}
    (hP : P.AdmitsComputableSolutions)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C) :
    P.AdmitsPreservation C := by
  intro A hA X hX hXA
  obtain ⟨Y, hY, hYX⟩ := admitsComputableSolutions_iff.1 hP X hX
  exact ⟨Y, hY, hdown hA (Set.join_turingReducible (hYX.trans hXA) (TuringReducible.refl _))⟩

/-- Cone avoidance is preservation of every non-computability class `{A | ¬ C ≤_T A}`. -/
theorem admitsConeAvoidance_iff_forall_admitsPreservation {P : Problem} :
    P.AdmitsConeAvoidance ↔
      ∀ C : Set ℕ, P.AdmitsPreservation {A | ¬TuringReducible C.oracle A.oracle} := by
  rw [admitsConeAvoidance_iff]
  constructor
  · intro h C A hA X hX hXA
    exact h A C X hA hX hXA
  · intro h A C X hCA hX hXA
    exact h C A hCA X hX hXA

/-- Admitting low solutions is preservation of every jump-bounded class `{A | A' ≤_T g}`. -/
theorem admitsLowSolutions_iff_forall_admitsPreservation {P : Problem} :
    P.AdmitsLowSolutions ↔
      ∀ g : ℕ →. ℕ, P.AdmitsPreservation {A | TuringReducible A.jump.oracle g} := by
  rw [admitsLowSolutions_iff]
  constructor
  · intro h g A hA X hX hXA
    obtain ⟨Y, hY, hlow⟩ := h A X hX hXA
    exact ⟨Y, hY, hlow.trans hA⟩
  · intro h A X hX hXA
    exact h A.jump.oracle A (TuringReducible.refl _) X hX hXA

end Problem

/-- Computable reducibility transfers preservation downward for any class downward closed under
Turing reducibility. -/
theorem ComputableReducible.admitsPreservation {P Q : Problem} {C : Set (Set ℕ)}
    (h : P ≤_c Q)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) : P.AdmitsPreservation C := by
  intro A hA X hX hXA
  obtain ⟨X', hX', hX'A, hback⟩ := h.exists_instance_of_turingReducible hX hXA
  obtain ⟨Y', hY', hY'A⟩ := hQ A hA X' hX' hX'A
  obtain ⟨Y, hY, hYA⟩ := hback Y' hY'
  exact ⟨Y, hY, hdown hY'A hYA⟩

/-- `ω`-model reducibility transfers preservation downward for any class downward closed under
Turing reducibility. -/
theorem OmegaModelReducible.admitsPreservation {P Q : Problem} {C : Set (Set ℕ)}
    (h : P ≤_ω Q)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) : P.AdmitsPreservation C := by
  intro A₀ hA₀ X hX hXA₀
  obtain ⟨S, hTI, -, hA₀S, hSC, hmodQ⟩ :=
    exists_isTuringIdeal_mem_subset (P := Q) hA₀ hdown fun A Z hA hZ hZA => hQ A hA Z hZ hZA
  obtain ⟨Y, hY, hYS⟩ :=
    modelsProblem_iff.1 (omegaModelReducible_iff.1 h S hTI hmodQ) X hX
      (hTI.mem_of_turingReducible hA₀S hXA₀)
  exact ⟨Y, hY, hSC (hTI.join_mem hYS hA₀S)⟩

/-- **General `ω`-model separation theorem** (Dzhafarov–Mummert, Theorem 4.6.13): if `C` is
downward closed under Turing reducibility, `Q` admits preservation of `C`, and `P` does not, then
there is a countable Turing ideal `S ⊆ C` satisfying `Q` and not `P`. -/
theorem exists_isTuringIdeal_modelsProblem_not_modelsProblem {P Q : Problem} {C : Set (Set ℕ)}
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) (hP : ¬P.AdmitsPreservation C) :
    ∃ S : Set (Set ℕ), IsTuringIdeal S ∧ S.Countable ∧ S ⊆ C ∧
      ModelsProblem S Q ∧ ¬ModelsProblem S P := by
  rw [Problem.admitsPreservation_iff] at hP
  push Not at hP
  obtain ⟨A₀, hA₀, X, hX, hXA₀, hno⟩ := hP
  obtain ⟨S, hTI, hcnt, hA₀S, hSC, hmodQ⟩ :=
    exists_isTuringIdeal_mem_subset (P := Q) hA₀ hdown fun A Z hA hZ hZA => hQ A hA Z hZ hZA
  refine ⟨S, hTI, hcnt, hSC, hmodQ, fun hmodP => ?_⟩
  obtain ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 hmodP X hX (hTI.mem_of_turingReducible hA₀S hXA₀)
  exact hno Y hY (hSC (hTI.join_mem hYS hA₀S))

/-- If a Turing-downward-closed class is preserved by `Q` and not by `P`, then `P` is not
`ω`-model reducible to `Q`. -/
theorem not_omegaModelReducible_of_admitsPreservation {P Q : Problem} {C : Set (Set ℕ)}
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ C → TuringReducible X.oracle Y.oracle → X ∈ C)
    (hQ : Q.AdmitsPreservation C) (hP : ¬P.AdmitsPreservation C) : ¬P ≤_ω Q := by
  intro hred
  obtain ⟨S, hTI, -, -, hmodQ, hnotP⟩ :=
    exists_isTuringIdeal_modelsProblem_not_modelsProblem hdown hQ hP
  exact hnotP (omegaModelReducible_iff.1 hred S hTI hmodQ)

end TauCeti.ReverseMathematics
