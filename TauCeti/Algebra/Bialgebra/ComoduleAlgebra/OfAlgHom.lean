/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic

/-!
# Comodule algebras from algebra homomorphisms

A coaction on an algebra that is given as an algebra homomorphism `ρ : A →ₐ[R] A ⊗[R] H` is often
shown to be coassociative and counital by comparing algebra homomorphisms. This file makes a
comodule algebra from such a `ρ` (`TauCeti.ComoduleAlgebra.ofAlgHom`). It translates the two laws
to the identities of linear maps in the definition of a comodule.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace ComoduleAlgebra

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  (ρ : A →ₐ[R] A ⊗[R] H)
  (hassoc : ((Algebra.TensorProduct.assoc R R R A H H).toAlgHom.comp
      (Algebra.TensorProduct.map ρ (AlgHom.id R H))).comp ρ =
    (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.comulAlgHom R H)).comp ρ)
  (hcounit : (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.counitAlgHom R H)).comp ρ =
    Algebra.TensorProduct.includeLeft)

/-- The comodule algebra whose coaction is an algebra homomorphism `ρ`, from the coassociativity and
counit laws as identities of algebra homomorphisms. -/
@[implicit_reducible]
def ofAlgHom : ComoduleAlgebra R H A where
  coact := ρ.toLinearMap
  coassoc := by
    have h := congrArg AlgHom.toLinearMap hassoc
    simpa [LinearMap.rTensor_def, LinearMap.lTensor_def, LinearMap.comp_assoc,
      TensorProduct.AlgebraTensorModule.assoc_eq, TensorProduct.AlgebraTensorModule.map_eq] using h
  lTensor_counit_comp_coact := by
    have h := congrArg AlgHom.toLinearMap hcounit
    refine Eq.trans ?_ (h.trans ?_)
    · simp [LinearMap.lTensor_def, TensorProduct.AlgebraTensorModule.map_eq]
    · ext x
      simp
  coact_one := map_one ρ
  coact_mul := map_mul ρ

/-- The coaction of `ofAlgHom ρ` is `ρ`. -/
@[simp]
theorem coactAlgHom_ofAlgHom :
    letI := ofAlgHom ρ hassoc hcounit
    coactAlgHom R H A = ρ := by
  let := ofAlgHom ρ hassoc hcounit
  exact AlgHom.ext fun x ↦ coactAlgHom_apply x

end ComoduleAlgebra

end TauCeti
