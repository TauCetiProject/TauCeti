/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Coefficient

/-!
# Adjoint root profiles in type F₄

The forty-eight roots of the pinned F₄ datum, given by the positive coefficient table and its
negative in the Bourbaki-numbered simple-root basis, compute the adjoint profile of any integral
labelled F₄ diagram. Among diagrams labelled by `0`, `1`, `2`, the profile determines the diagram,
without imposing the necessary inequalities on the graded multiplicities of a triple. In
particular it is injective on the candidate characteristics
(`TauCeti.DynkinType.candidateCharacteristics`), among which is the principal labelling
`(2, 2, 2, 2)`.

The profile formula and separation proof follow the G₂ formalizations
`adjointRootProfile_G2_apply` and `adjointRootProfile_G2_injective`.

The highest-root coefficients `(2, 3, 4, 2)` bound the support of the profile of any integral
labels, including negative ones.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9 and Table 3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VIII.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- A root-counting formula for the profile using the positive F₄ coefficient table and
its negative. -/
theorem adjointRootProfile_F4_apply (ht : F4.Valid) (a : Fin 4 → ℤ) (m : ℤ) :
    F4.adjointRootProfile ht a m = (if m = 0 then 4 else 0) +
      (Finset.univ.filter fun k : Fin 48 ↦
        ∑ i, f4SignedCoefficients f4RootCoefficients k i * a i = m).card := by
  simpa +instances only [rank, numRoots, simpleRootCoefficients_F4] using
    F4.adjointRootProfile_apply ht a m

/-- The absolute-value weighting of the highest-root coefficients `(2, 3, 4, 2)` bounds the
support, including for negative integral labels. -/
theorem adjointRootProfile_F4_eq_zero_of_bound_lt_abs (ht : F4.Valid)
    (a : Fin 4 → ℤ) {m : ℤ} (hm : (∑ i, |a i| * ![2, 3, 4, 2] i) < |m|) :
    F4.adjointRootProfile ht a m = 0 :=
  F4.adjointRootProfile_eq_zero_of_bound_lt_abs ht (simpleRootCoefficients_F4_le ht) a hm

/-- In F₄ the adjoint root profile separates all diagrams with labels `0`, `1`, `2`, without
needing the extra inequalities satisfied by characteristics of triples. -/
theorem adjointRootProfile_F4_injective (ht : F4.Valid) :
    Function.Injective fun a : Fin 4 → Fin 3 ↦
      F4.adjointRootProfile ht (fun i ↦ (a i : ℤ)) := by
  have hi : Function.Injective fun a : Fin 4 → Fin 3 ↦
      (fun m : Fin 9 ↦ F4.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ)) := by
    simp +instances only [adjointRootProfile_F4_apply, rank,
      f4SignedCoefficients_apply, f4RootCoefficients_apply]
    decide
  exact Function.Injective.of_comp (f := fun p : ℤ →₀ ℕ ↦ fun m : Fin 9 ↦ p (m : ℤ)) hi

/-- In F₄ the adjoint root profile is injective on the candidate characteristics. -/
theorem adjointRootProfile_F4_injOn_candidateCharacteristics (ht : F4.Valid) :
    Set.InjOn (fun a : Fin 4 → Fin 3 ↦ F4.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      (F4.candidateCharacteristics ht) :=
  (adjointRootProfile_F4_injective ht).injOn

/-- The principal labelling `(2, 2, 2, 2)` is a candidate characteristic of F₄. -/
theorem two_mem_candidateCharacteristics_F4 (ht : F4.Valid) :
    2 ∈ F4.candidateCharacteristics ht := by
  refine (mem_candidateCharacteristics_iff_of_le F4 ht (simpleRootCoefficients_F4_le ht)
    (B := 22) (by decide)).2 ⟨fun _ ↦ rfl, ?_⟩
  simp +instances only [adjointRootProfile_F4_apply, rank, f4SignedCoefficients_apply,
    f4RootCoefficients_apply]
  decide

end TauCeti.DynkinType
