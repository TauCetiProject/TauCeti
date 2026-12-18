/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Coefficient

/-!
# Adjoint root profiles in type F₄

The forty-eight roots of the pinned F₄ datum, given by the positive coefficient table and its
negative in the Bourbaki-numbered simple-root basis, compute the adjoint profile of any integral
labelled F₄ diagram. Among diagrams labelled by `0`, `1`, `2`, the profile determines the diagram;
indeed, its coefficients in degrees zero through eight suffice. This separates all such
diagrams, without imposing the necessary inequalities on the graded multiplicities of a triple.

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

/-- In F₄ the adjoint root profile separates all diagrams with labels `0`, `1`, `2`, without
needing the extra inequalities satisfied by characteristics of triples. -/
theorem adjointRootProfile_F4_injective (ht : F4.Valid) :
    Function.Injective fun a : Fin 4 → Fin 3 ↦
      F4.adjointRootProfile ht (fun i ↦ (a i : ℤ)) := by
  have hi : Function.Injective fun a : Fin 4 → Fin 3 ↦
      (fun m : Fin 9 ↦ F4.adjointRootProfile ht (fun i ↦ (a i : ℤ)) (m : ℤ)) := by
    simp +instances only [adjointRootProfile_F4_apply, rank,
      f4SignedCoefficients, f4RootCoefficients]
    decide
  intro a b hab
  apply hi
  funext m
  exact DFunLike.congr_fun hab (m : ℤ)

end TauCeti.DynkinType
