/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Coefficient

/-!
# Adjoint root profiles in type G₂

The twelve Bourbaki-numbered roots compute the adjoint profile of any integral labelled
G₂ diagram. Among diagrams labelled by `0`, `1`, `2`, the profile determines the diagram;
indeed, just its coefficients in degrees zero through four suffice. Thus the separation
holds even before imposing the necessary inequalities on the graded multiplicities of a triple.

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

end TauCeti.DynkinType
