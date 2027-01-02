/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower

/-!
# The determinant of the adjoint representation on a diagonalizable subgroup

Let `π : H →ₐc[k] k[X]` present a homomorphism `D(X) → G = Spec H` over a field `k` from a
diagonalizable group, for instance the inclusion of a split torus. The character `det Ad` of `G`
restricts on `D(X)` to the product of the weights `χ` of `D(X)` on the Lie algebra of `G`, each with
multiplicity the dimension of its weight space `𝔤_χ`.

If `G` is a parabolic subgroup of a reductive group over a local field, the absolute value of
`det Ad` is the modular character of its group of points. The trivial weight space plays no role.

## Main results

* `BialgHom.map_adjointDeterminant`: the restriction of `det Ad` to `D(X)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open TauCeti

namespace Derivation

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X)

/-- Only finitely many adjoint weight spaces are nonzero. -/
theorem finite_setOf_adjointWeightSpace_ne_bot : {χ | adjointWeightSpace π χ ≠ ⊥}.Finite :=
  ((finite_nontrivialAdjointWeights π).insert 1).subset fun χ hχ ↦
    (em (χ = 1)).imp id fun h ↦ mem_nontrivialAdjointWeights.mpr ⟨h, hχ⟩

/-- **The determinant of the adjoint representation on a diagonalizable subgroup** is the product of
the nontrivial weights `χ` of `D(X)` on the Lie algebra, each with multiplicity `dim 𝔤_χ`. -/
theorem _root_.BialgHom.map_adjointDeterminant :
    π (adjointDeterminant k H : H) = MonoidAlgebra.single
      (∏ᶠ χ ∈ nontrivialAdjointWeights π, χ ^ Module.finrank k (adjointWeightSpace π χ)) 1 := by
  classical
  let := adjointComodule (R := k) (H := H)
  obtain ⟨ι, _, b, wt, hb⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace
    (Module.Dual k (Bialgebra.CotangentSpace k H)) π.toCoalgHom
  rw [val_adjointDeterminant b,
    DiagonalizableGroup.map_det_coefficientMatrix_of_forall_mem_weightSpace π b hb]
  congr 1
  have h := (b.detWeight_biSup_diagonalizableGroupWeightSpace_eq_prod hb Set.univ).symm.trans
    (DiagonalizableGroup.detWeight_biSup_weightSpace _ π.toCoalgHom Set.univ)
  simp only [Set.mem_univ, Finset.filter_true, finprod_true] at h
  refine h.trans (finprod_congr fun χ ↦ ?_)
  rw [← adjointWeightSpace_eq_weightSpace]
  by_cases h₁ : χ = 1
  · simp [h₁]
  by_cases hχ : adjointWeightSpace π χ = ⊥
  · rw [hχ, finrank_bot, pow_zero, finprod_one]
  · simp [mem_nontrivialAdjointWeights, h₁, hχ]

end Derivation
