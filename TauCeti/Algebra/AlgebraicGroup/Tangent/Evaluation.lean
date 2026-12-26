/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
public import TauCeti.RingTheory.Derivation.Comp

/-!
# Evaluating derivations at the identity

For a coordinate map `f : A →ₐ[k] S`, restrict a derivation of `S` along `f`
and apply a linear map on its values that carries the action of a coordinate
to multiplication by its value at the identity. The result is a tangent vector
at the counit of `A`.

For instance, take `S` to be an algebra of smooth functions on a Lie group.
A derivation with values in `S` can be evaluated at the identity. A point
derivation there can instead be used directly, with the identity on its values.
This gives the comparison map from analytic to algebraic tangent vectors.
-/

public noncomputable section

open TauCeti.Bialgebra

namespace AlgHom

variable {k A S B M : Type*} [CommSemiring k] [CommSemiring A] [Bialgebra k A]
  [CommSemiring S] [Algebra k S] [Semiring B] [Algebra k B] [AddCommMonoid M]
  [Module k M] [Module S M] [SMulCommClass k S M]
  (f : A →ₐ[k] S) (q : M →ₗ[k] B)
  (hq : ∀ a m, q (f a • m) = Coalgebra.counit (R := k) a • q m)

/-- Restrict derivations along `f` and evaluate their values via `q`. The compatibility
`hq` makes the result an algebraic tangent vector at the identity. -/
def tangentAtCounit : Derivation k S M →ₗ[k] Derivation k A (CounitAlgebra k A B) :=
  f.derivationComp ((CounitAlgebra.algEquivSelf k A B).symm.toLinearMap ∘ₗ q) (by
    intro a m
    apply (CounitAlgebra.algEquivSelf k A B).injective
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
      CounitAlgebra.algEquivSelf_smul, hq]
    rw [Algebra.smul_def])

@[simp]
theorem tangentAtCounit_apply (D : Derivation k S M) (a : A) :
    f.tangentAtCounit q hq D a = (CounitAlgebra.algEquivSelf k A B).symm (q (D (f a))) := by
  rw [tangentAtCounit, derivationComp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]

/-- Read the value in the original coefficient algebra. Use this as a rewrite before
simplifying, since `CounitAlgebra.algEquivSelf_apply` already simplifies the outer map. -/
theorem algEquivSelf_tangentAtCounit_apply (D : Derivation k S M) (a : A) :
    CounitAlgebra.algEquivSelf k A B (f.tangentAtCounit q hq D a) = q (D (f a)) := by
  rw [tangentAtCounit_apply, AlgEquiv.apply_symm_apply]

end AlgHom
