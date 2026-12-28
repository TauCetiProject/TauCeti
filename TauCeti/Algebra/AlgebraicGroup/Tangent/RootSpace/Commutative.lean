/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# A commutative group has no nontrivial adjoint weights

The adjoint action of a commutative affine group on its Lie algebra is trivial, so a diagonalizable
group mapping to it has only the trivial adjoint weight. In particular a torus has no roots.

## Main results

* `Derivation.nontrivialAdjointWeights_eq_empty_of_isCocomm`: there are no nontrivial adjoint
  weights in a commutative group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti

attribute [local instance] adjointComodule

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup M]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **A commutative group has no nontrivial adjoint weights.** -/
@[simp]
theorem nontrivialAdjointWeights_eq_empty_of_isCocomm [Coalgebra.IsCocomm R H]
    (π : H →ₐc[R] MonoidAlgebra R M) : nontrivialAdjointWeights π = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun α h ↦ ?_
  obtain ⟨hα, hne⟩ := mem_nontrivialAdjointWeights.mp h
  refine hne ?_
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  -- The universal point of the diagonalizable group acts on `x` by `α`, and also trivially.
  have h := endOfPoint_tmul_of_mem_adjointWeightSpace π (AlgHom.id R _) 1 hx
  rw [AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm, one_mul, AlgHom.id_apply] at h
  -- Compare the coefficients of the group element `1`.
  have h1 := congrArg (TensorProduct.lid R _ ∘
    (FunLike.evalLinearMap R (M →₀ R) (1 : M) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap).rTensor _) h
  simpa [MonoidAlgebra.one_def, Finsupp.single_apply, hα] using h1

end Derivation
