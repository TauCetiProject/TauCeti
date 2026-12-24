/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

/-!
# Evaluating derivations at the identity

Let `f` realize a coordinate algebra in a function algebra `S`, with
evaluation `p` at the identity. Restrict a derivation of `S` to the
coordinates and evaluate it at the identity. The result is an algebraic
tangent vector. This is used to compare analytic and algebraic tangent
spaces in AutomorphicFormsOnReductiveGroups §5.1.
-/

public noncomputable section

namespace TauCeti.Bialgebra

variable {k A S B : Type*} [CommSemiring k] [CommSemiring A] [_root_.Bialgebra k A]
  [CommSemiring S] [Algebra k S] [Semiring B] [Algebra k B] (f : A →ₐ[k] S)
  (p : S →ₐ[k] B) (hp : ∀ a, p (f a) = algebraMap k B (Coalgebra.counit (R := k) a))

local notation "C" => CounitAlgebra k A B

/-- Restrict derivations along the given coordinate map, then evaluate at the identity.
The resulting linear map takes values in the algebraic tangent space. -/
def tangentAtCounit : Derivation k S S →ₗ[k] Derivation k A C :=
  letI : Algebra A S := f.toAlgebra
  letI : IsScalarTower k A S := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let q : S →ₗ[A] C :=
    { toFun := fun x ↦ (CounitAlgebra.algEquivSelf k A B).symm (p x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' := by
        intro a x
        apply (CounitAlgebra.algEquivSelf k A B).injective
        rw [RingHom.id_apply, CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply, Algebra.smul_def, map_mul]
        exact congrArg (· * p x) (hp a) }
  (q.compDer (R := k)).restrictScalars k ∘ₗ
    (Derivation.compAlgebraMapL k A S S).restrictScalars k

/-- Evaluate the tangent vector using the canonical equivalence on its coefficients.
Use this as a rewrite before simplifying the equivalence away. -/
theorem tangentAtCounit_apply (D : Derivation k S S) (a : A) :
    CounitAlgebra.algEquivSelf k A B (tangentAtCounit f p hp D a) = p (D (f a)) := by
  unfold tangentAtCounit
  exact (CounitAlgebra.algEquivSelf k A B).apply_symm_apply _

end TauCeti.Bialgebra
