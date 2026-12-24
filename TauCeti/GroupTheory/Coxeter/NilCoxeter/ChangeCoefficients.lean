/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Skew

/-!
# Equivariant changes of coefficients in skew nilCoxeter algebras

An equivariant algebra homomorphism on coefficient rings induces a homomorphism of
skew nilCoxeter algebras by applying it to each coefficient in the standard expansion.
An equivariant coefficient equivalence induces an algebra equivalence.
-/

public section

noncomputable section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {R A A' : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring A']
  [Algebra R A] [Algebra R A'] {ρ : W →* (A ≃ₐ[R] A)} {ρ' : W →* (A' ≃ₐ[R] A')}
  (f : A →ₐ[R] A') (hf : ∀ w a, f (ρ w a) = ρ' w (f a))

/-- An equivariant coefficient homomorphism induces a map of skew nilCoxeter algebras. -/
def skewNilCoxeterMap :
    cs.skewNilCoxeterAlgebra ρ →ₐ[R] cs.skewNilCoxeterAlgebra ρ' :=
  cs.skewNilCoxeterLift ρ ((cs.skewNilCoxeterCoeff ρ').comp f)
    (cs.skewNilCoxeterT ρ') (cs.skewNilCoxeterT_one ρ') (cs.skewNilCoxeterT_mul ρ')
    (fun w a => by
      simp only [AlgHom.comp_apply, hf]
      exact cs.skewNilCoxeterT_mul_skewNilCoxeterCoeff ρ' w (f a))

/-- The induced map applies the coefficient homomorphism to embedded coefficients. -/
@[simp] theorem skewNilCoxeterMap_skewNilCoxeterCoeff (a : A) :
    cs.skewNilCoxeterMap f hf (cs.skewNilCoxeterCoeff ρ a) =
      cs.skewNilCoxeterCoeff ρ' (f a) :=
  cs.skewNilCoxeterLift_skewNilCoxeterCoeff ..

/-- The induced map fixes standard nilCoxeter elements. -/
@[simp] theorem skewNilCoxeterMap_skewNilCoxeterT (w : W) :
    cs.skewNilCoxeterMap f hf (cs.skewNilCoxeterT ρ w) = cs.skewNilCoxeterT ρ' w :=
  cs.skewNilCoxeterLift_skewNilCoxeterT ..

variable (f : A ≃ₐ[R] A') (hf : ∀ w a, f (ρ w a) = ρ' w (f a))

private theorem skewNilCoxeterMap_comp_symm :
    (cs.skewNilCoxeterMap f.symm.toAlgHom (fun w a => by
      simp only [AlgEquiv.toAlgHom_apply]
      apply f.injective
      rw [f.apply_symm_apply, hf, f.apply_symm_apply])).comp (cs.skewNilCoxeterMap f.toAlgHom hf) =
      AlgHom.id R _ := by
  apply cs.skewNilCoxeterAlgebra_hom_ext
  · intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [cs.skewNilCoxeterMap_skewNilCoxeterCoeff f.toAlgHom hf]
    rw [skewNilCoxeterMap_skewNilCoxeterCoeff]
    simp
  · intro w
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [cs.skewNilCoxeterMap_skewNilCoxeterT f.toAlgHom hf]
    rw [skewNilCoxeterMap_skewNilCoxeterT]

/-- An equivariant coefficient equivalence induces an algebra equivalence fixing the standard
nilCoxeter elements. -/
def skewNilCoxeterCoefficientEquiv :
    cs.skewNilCoxeterAlgebra ρ ≃ₐ[R] cs.skewNilCoxeterAlgebra ρ' :=
  let hsymm : ∀ w a, f.symm (ρ' w a) = ρ w (f.symm a) := fun w a => by
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]
  AlgEquiv.ofAlgHom (cs.skewNilCoxeterMap f.toAlgHom hf)
    (cs.skewNilCoxeterMap f.symm.toAlgHom hsymm)
    (cs.skewNilCoxeterMap_comp_symm f.symm hsymm) (cs.skewNilCoxeterMap_comp_symm f hf)

/-- The induced equivalence applies the coefficient equivalence to embedded coefficients. -/
@[simp]
theorem skewNilCoxeterCoefficientEquiv_skewNilCoxeterCoeff (a : A) :
    cs.skewNilCoxeterCoefficientEquiv f hf (cs.skewNilCoxeterCoeff ρ a) =
      cs.skewNilCoxeterCoeff ρ' (f a) :=
  cs.skewNilCoxeterMap_skewNilCoxeterCoeff f.toAlgHom hf a

/-- The induced equivalence fixes each standard nilCoxeter element. -/
@[simp]
theorem skewNilCoxeterCoefficientEquiv_skewNilCoxeterT (w : W) :
    cs.skewNilCoxeterCoefficientEquiv f hf (cs.skewNilCoxeterT ρ w) = cs.skewNilCoxeterT ρ' w :=
  cs.skewNilCoxeterMap_skewNilCoxeterT f.toAlgHom hf w

end CoxeterSystem
