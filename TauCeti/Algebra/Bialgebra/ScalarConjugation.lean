/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Scalar conjugation of bialgebra morphisms

An automorphism of the scalar ring over the base ring acts on maps between extended bialgebras by
conjugation with its actions on the scalar tensor factors.
-/

public section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)
open TauCeti.ScalarAut

namespace BialgHom

variable {k K A B C : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Semiring B] [Semiring C] [Bialgebra k A] [Bialgebra k B] [Bialgebra k C]

private noncomputable def scalarConjAlgHom (σ : K ≃ₐ[k] K)
    (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) : K ⊗[k] A →ₐ[K] K ⊗[k] B :=
  AlgHom.liftEquiv k K A _ <|
    (toAlgAut σ).toAlgHom.comp ((AlgHom.liftEquiv k K A _).symm f)

private theorem scalarConjAlgHom_tmul (σ : K ≃ₐ[k] K)
    (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (s : K) (a : A) :
    scalarConjAlgHom σ f (s ⊗ₜ a) = s • σ • f (1 ⊗ₜ a) := by
  simp [scalarConjAlgHom, toAlgAut_apply, tensorProductMap_eq_smul]

private theorem scalarConjAlgHom_apply (σ : K ≃ₐ[k] K)
    (f : K ⊗[k] A →ₐ[K] K ⊗[k] B) (x : K ⊗[k] A) :
    scalarConjAlgHom σ f x = σ • f (σ⁻¹ • x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [scalarConjAlgHom_tmul, smul_tmul,
      TensorProduct.tmul_eq_smul_one_tmul (σ⁻¹ s) a, map_smul, smul_smulₛₗ]
    simp
  | add x y hx hy =>
    simp only [map_add, smul_add_tensor, hx, hy]

private theorem counit_scalar_smul (σ : K ≃ₐ[k] K) (x : K ⊗[k] B) :
    Coalgebra.counit (R := K) (σ • x) = σ (Coalgebra.counit (R := K) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp [TensorProduct.counit_tmul, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [smul_add_tensor, map_add, hx, hy]

private theorem comul_scalar_smul (σ : K ≃ₐ[k] K) (x : K ⊗[k] B) :
    distribBaseChange k K B B (σ • (distribBaseChange k K B B).symm
      (Coalgebra.comul (R := K) x)) = Coalgebra.comul (R := K) (σ • x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [smul_tmul, TauCeti.Coalgebra.baseChange_comul_tmul, LinearEquiv.symm_apply_apply]
  | add x y hx hy => simp only [smul_add_tensor, map_add, hx, hy]

private theorem distribBaseChange_scalar_smul_tmul (σ : K ≃ₐ[k] K)
    (x y : K ⊗[k] B) :
    distribBaseChange k K B B (σ • (distribBaseChange k K B B).symm
      (x ⊗ₜ[K] y)) = (σ • x) ⊗ₜ[K] (σ • y) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    induction y using TensorProduct.inductionOn with
    | tmul t c =>
      apply (distribBaseChange k K B B).symm.injective
      simp only [LinearEquiv.symm_apply_apply, smul_tmul, map_mul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, smul_add_tensor, map_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, smul_add_tensor, map_add, hx, hy]

/-- Conjugate a morphism of scalar-extended bialgebras by a scalar automorphism. -/
noncomputable def scalarConj (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    K ⊗[k] A →ₐc[K] K ⊗[k] B :=
  BialgHom.ofAlgHom (scalarConjAlgHom σ f.toAlgHom) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      scalarConjAlgHom_tmul,
      one_smul, counit_scalar_smul, coe_toAlgHom, CoalgHomClass.counit_comp_apply]
    simp [TensorProduct.counit_tmul, Algebra.smul_def]) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [scalarConjAlgHom_tmul, one_smul, coe_toAlgHom, ← comul_scalar_smul,
      ← CoalgHomClass.map_comp_comul_apply, TauCeti.Coalgebra.baseChange_comul_tmul]
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp [scalarConjAlgHom_tmul, distribBaseChange_scalar_smul_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add,
        TauCeti.ScalarAut.smul_add_tensor, hx, hy])

/-- Scalar conjugation applies the inverse automorphism on the input and the automorphism
on the output. -/
theorem scalarConj_apply (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) (x : K ⊗[k] A) :
    f.scalarConj σ x = σ • f (σ⁻¹ • x) :=
  scalarConjAlgHom_apply σ f.toAlgHom x

/-- Scalar conjugation acts on the values of the original algebra's elements. -/
@[simp]
theorem scalarConj_one_tmul (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) (a : A) :
    f.scalarConj σ (1 ⊗ₜ a) = σ • f (1 ⊗ₜ a) := by
  simp [scalarConj_apply]

private theorem toAlgAut_eq_smul (σ : K ≃ₐ[k] K) (x : K ⊗[k] A) :
    toAlgAut σ x = σ • x := by
  rw [toAlgAut_apply, tensorProductMap_eq_smul]

/-- The identity scalar automorphism fixes each morphism. -/
@[simp]
theorem scalarConj_one (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) : f.scalarConj 1 = f := by
  apply BialgHom.ext
  intro a
  simp only [scalarConj_apply, inv_one, ← toAlgAut_eq_smul, map_one, AlgEquiv.one_apply]

/-- The product of scalar automorphisms acts by successive scalar conjugation. -/
theorem scalarConj_mul (σ τ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    f.scalarConj (σ * τ) = (f.scalarConj τ).scalarConj σ := by
  apply BialgHom.ext
  intro a
  simp only [scalarConj_apply, mul_inv_rev, ← toAlgAut_eq_smul, map_mul, AlgEquiv.mul_apply]

/-- Scalar conjugation commutes with composition of morphisms. -/
theorem scalarConj_comp (σ : K ≃ₐ[k] K) (g : K ⊗[k] B →ₐc[K] K ⊗[k] C)
    (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    (g.comp f).scalarConj σ = (g.scalarConj σ).comp (f.scalarConj σ) := by
  apply BialgHom.ext
  intro a
  simp only [scalarConj_apply, BialgHom.comp_apply, ← toAlgAut_eq_smul, map_inv]
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end BialgHom
