/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Skew

/-!
# Equivariant changes of coefficients in skew nilCoxeter algebras

An equivariant algebra equivalence on coefficient rings induces an equivalence of
skew nilCoxeter algebras by applying it to each coefficient in the standard expansion.
-/

public section

noncomputable section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {R A A' : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring A']
  [Algebra R A] [Algebra R A'] {ρ : W →* (A ≃ₐ[R] A)} {ρ' : W →* (A' ≃ₐ[R] A')}
  (f : A ≃ₐ[R] A') (hf : ∀ w a, f (ρ w a) = ρ' w (f a))

private def skewCoefficientHom :
    cs.skewNilCoxeterAlgebra ρ →ₐ[R] cs.skewNilCoxeterAlgebra ρ' :=
  cs.skewNilCoxeterLift ρ ((cs.skewNilCoxeterCoeff ρ').comp f.toAlgHom)
    (cs.skewNilCoxeterT ρ') (cs.skewNilCoxeterT_one ρ') (cs.skewNilCoxeterT_mul ρ')
    (fun w a => by
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hf]
      exact cs.skewNilCoxeterT_mul_skewNilCoxeterCoeff ρ' w (f a))

@[simp] private theorem skewCoefficientHom_coeff (a : A) :
    cs.skewCoefficientHom f hf (cs.skewNilCoxeterCoeff ρ a) =
      cs.skewNilCoxeterCoeff ρ' (f a) :=
  cs.skewNilCoxeterLift_skewNilCoxeterCoeff ..

@[simp] private theorem skewCoefficientHom_T (w : W) :
    cs.skewCoefficientHom f hf (cs.skewNilCoxeterT ρ w) = cs.skewNilCoxeterT ρ' w :=
  cs.skewNilCoxeterLift_skewNilCoxeterT ..

private theorem skewCoefficientHom_comp_symm :
    (cs.skewCoefficientHom f.symm (fun w a => by
      apply f.injective
      rw [f.apply_symm_apply, hf, f.apply_symm_apply])).comp (cs.skewCoefficientHom f hf) =
      AlgHom.id R _ := by
  apply cs.skewNilCoxeterAlgebra_hom_ext <;> intros <;> simp

/-- An equivariant coefficient equivalence induces an algebra equivalence fixing the standard
nilCoxeter elements. -/
def skewNilCoxeterCoefficientEquiv :
    cs.skewNilCoxeterAlgebra ρ ≃ₐ[R] cs.skewNilCoxeterAlgebra ρ' :=
  let hsymm : ∀ w a, f.symm (ρ' w a) = ρ w (f.symm a) := fun w a => by
    apply f.injective
    rw [f.apply_symm_apply, hf, f.apply_symm_apply]
  AlgEquiv.ofAlgHom (cs.skewCoefficientHom f hf) (cs.skewCoefficientHom f.symm hsymm)
    (cs.skewCoefficientHom_comp_symm f.symm hsymm) (cs.skewCoefficientHom_comp_symm f hf)

/-- The induced equivalence applies the coefficient equivalence to embedded coefficients. -/
@[simp]
theorem skewNilCoxeterCoefficientEquiv_coeff (a : A) :
    cs.skewNilCoxeterCoefficientEquiv f hf (cs.skewNilCoxeterCoeff ρ a) =
      cs.skewNilCoxeterCoeff ρ' (f a) :=
  cs.skewCoefficientHom_coeff f hf a

/-- The induced equivalence fixes each standard nilCoxeter element. -/
@[simp]
theorem skewNilCoxeterCoefficientEquiv_T (w : W) :
    cs.skewNilCoxeterCoefficientEquiv f hf (cs.skewNilCoxeterT ρ w) = cs.skewNilCoxeterT ρ' w :=
  cs.skewCoefficientHom_T f hf w

end CoxeterSystem
