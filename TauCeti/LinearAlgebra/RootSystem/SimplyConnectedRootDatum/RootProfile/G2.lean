/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Candidate
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Coefficient

/-!
# Adjoint root profiles in type G₂

The twelve Bourbaki-numbered roots compute the adjoint profile of any integral labelled
G₂ diagram. Among diagrams labelled by `0`, `1`, `2`, the profile determines the diagram;
indeed, just its coefficients in degrees zero through four suffice. Thus the separation
holds even before imposing the necessary inequalities on the graded multiplicities of a triple.

In particular the profile is injective on the candidate characteristics
(`TauCeti.DynkinType.candidateCharacteristics`). These are listed explicitly: there are seven,
`(0, 0)`, `(0, 1)`, `(0, 2)`, `(1, 0)`, `(1, 1)`, `(1, 2)` and `(2, 2)`, while G₂ has only five
nilpotent orbits, so membership is a necessary condition only.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, Appendix, Lemma 10.9 and Table 4.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate IX.
-/

public noncomputable section

namespace TauCeti.DynkinType

/-- A root-counting formula for the profile, using the explicit G₂ coefficient table. -/
theorem adjointRootProfile_G2_apply (ht : G2.Valid) (a : Fin 2 → ℤ) (m : ℤ) :
    G2.adjointRootProfile ht a m = (if m = 0 then 2 else 0) +
      (Finset.univ.filter fun k : Fin 12 ↦
        g2Coeff k 0 * a 0 + g2Coeff k 1 * a 1 = m).card := by
  simpa +instances only [rank, numRoots, simpleRootCoefficients_G2, Fin.sum_univ_two] using
    G2.adjointRootProfile_apply ht a m

/-- In G₂ the adjoint root profile separates all diagrams with labels `0`, `1`, `2`, without
needing the extra inequalities satisfied by characteristics of triples. -/
theorem adjointRootProfile_G2_injective (ht : G2.Valid) :
    Function.Injective fun a : Fin 2 → Fin 3 ↦
      G2.adjointRootProfile ht (fun i ↦ (a i : ℤ)) := by
  have hi : Function.Injective fun a : Fin 2 → Fin 3 ↦
      (fun m : Fin 5 ↦ G2.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ)) := by
    simp +instances only [adjointRootProfile_G2_apply, rank, g2Coeff_apply]
    decide
  intro a b hab
  apply hi
  funext m
  exact DFunLike.congr_fun hab (m : ℤ)

/-- In G₂ the adjoint root profile is injective on the candidate characteristics. -/
theorem adjointRootProfile_G2_injOn_candidateCharacteristics (ht : G2.Valid) :
    Set.InjOn (fun a : Fin 2 → Fin 3 ↦ G2.adjointRootProfile ht (fun i ↦ (a i : ℤ)))
      (G2.candidateCharacteristics ht) :=
  (adjointRootProfile_G2_injective ht).injOn

/-- **The seven candidate characteristics of G₂.** Only five of them are characteristics of
triples: `(1, 1)` and `(1, 2)` pass the necessary conditions without being realised. -/
theorem mem_candidateCharacteristics_G2_iff (ht : G2.Valid) {a : Fin 2 → Fin 3} :
    a ∈ G2.candidateCharacteristics ht ↔ a = 0 ∨ a = ![0, 1] ∨ a = ![0, 2] ∨
      a = ![1, 0] ∨ a = ![1, 1] ∨ a = ![1, 2] ∨ a = 2 := by
  -- The labels are indexed by `Fin 2` rather than `Fin G2.rank`, so that the explicit vectors are
  -- decidable; the two index types agree only up to unfolding `G2.rank`, which `refine` performs.
  refine (mem_candidateCharacteristics_iff_of_le G2 ht (simpleRootCoefficients_G2_le ht)
    (B := 10) (by decide) (a := a)).trans ?_
  simp only [opposition_G2, Equiv.Perm.one_apply, implies_true, true_and]
  simp +instances only [adjointRootProfile_G2_apply, rank, g2Coeff_apply]
  decide +revert

/-- The principal labelling `(2, 2)` is a candidate characteristic of G₂. -/
theorem two_mem_candidateCharacteristics_G2 (ht : G2.Valid) :
    2 ∈ G2.candidateCharacteristics ht :=
  (mem_candidateCharacteristics_G2_iff ht (a := 2)).2 (by decide)

end TauCeti.DynkinType
