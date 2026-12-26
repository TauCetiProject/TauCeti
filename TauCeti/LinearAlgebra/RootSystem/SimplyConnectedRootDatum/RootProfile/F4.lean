/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Coefficient
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Bounds

/-!
# Adjoint root profiles in type F₄

The forty-eight roots of the pinned F₄ datum, given by the positive coefficient table and its
negative in the Bourbaki-numbered simple-root basis, compute the adjoint profile of any integral
labelled F₄ diagram. Among diagrams labelled by `0`, `1`, `2`, the profile determines the diagram,
without imposing the necessary inequalities on the graded multiplicities of a triple.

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
    F4.adjointRootProfile ht a m = 0 := by
  have hb (k : Fin 48) (i : Fin 4) : F4.simpleRootCoefficients ht k i ≤ ![2, 3, 4, 2] i := by
    rw [simpleRootCoefficients_F4, f4SignedCoefficients_apply]
    simp only [f4RootCoefficients_apply]
    decide +revert
  exact F4.adjointRootProfile_eq_zero_of_bound_lt_abs ht hb a hm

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

end TauCeti.DynkinType
