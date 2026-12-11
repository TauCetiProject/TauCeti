/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut

/-!
# Scalar conjugation of bialgebra morphisms

An automorphism of the scalar ring over the base ring acts on maps between extended bialgebras by
conjugation with its actions on the scalar tensor factors.
-/

public section

open scoped TensorProduct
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
  simp only [scalarConjAlgHom, AlgHom.liftEquiv_tmul, AlgHom.comp_apply,
    AlgHom.liftEquiv_symm_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg (s • ·) (smul_def σ (f (1 ⊗ₜ a))).symm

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

/-- Conjugate a morphism of scalar-extended bialgebras by a scalar automorphism. -/
noncomputable def scalarConj (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    K ⊗[k] A →ₐc[K] K ⊗[k] B :=
  BialgHom.ofAlgHom (scalarConjAlgHom σ f.toAlgHom) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      scalarConjAlgHom_tmul,
      one_smul, counit_smul, coe_toAlgHom, CoalgHomClass.counit_comp_apply]
    simp [TensorProduct.counit_tmul, Algebra.smul_def]) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [scalarConjAlgHom_tmul, one_smul, coe_toAlgHom, comul_smul,
      ← CoalgHomClass.map_comp_comul_apply, TauCeti.Coalgebra.baseChange_comul_tmul]
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        Algebra.TensorProduct.map_tmul, scalarConjAlgHom_tmul, one_smul,
        coe_toAlgHom, TensorProduct.map_tmul, semilinearMap_apply]
      -- The coalgebra and algebra coercions of a bialgebra map agree pointwise.
      rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])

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

/-- The identity scalar automorphism fixes each morphism. -/
@[simp]
theorem scalarConj_one (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) : f.scalarConj 1 = f := by
  apply BialgHom.ext
  intro a
  rw [scalarConj_apply, inv_one]
  exact (one_smul (K ≃ₐ[k] K) _).trans (congrArg f (one_smul (K ≃ₐ[k] K) a))

/-- The product of scalar automorphisms acts by successive scalar conjugation. -/
theorem scalarConj_mul (σ τ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    f.scalarConj (σ * τ) = (f.scalarConj τ).scalarConj σ := by
  apply BialgHom.ext
  intro a
  simp only [scalarConj_apply, mul_inv_rev]
  exact (mul_smul σ τ _).trans (congrArg (fun x ↦ σ • τ • f x) (mul_smul τ⁻¹ σ⁻¹ a))

/-- Scalar conjugation commutes with composition of morphisms. -/
theorem scalarConj_comp (σ : K ≃ₐ[k] K) (g : K ⊗[k] B →ₐc[K] K ⊗[k] C)
    (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    (g.comp f).scalarConj σ = (g.scalarConj σ).comp (f.scalarConj σ) := by
  apply BialgHom.ext
  intro a
  simp only [scalarConj_apply, BialgHom.comp_apply]
  exact congrArg (fun x ↦ σ • g x) (inv_smul_smul σ (f (σ⁻¹ • a))).symm

/-- Scalar conjugation fixes morphisms extended from the base ring. -/
@[simp]
theorem scalarConj_baseChange (σ : K ≃ₐ[k] K) (f : A →ₐc[k] B) :
    (Bialgebra.TensorProduct.map (BialgHom.id K K) f).scalarConj σ =
      Bialgebra.TensorProduct.map (BialgHom.id K K) f := by
  apply BialgHom.ext
  intro x
  rw [scalarConj_apply, ← coe_toAlgHom (Bialgebra.TensorProduct.map (BialgHom.id K K) f),
    Bialgebra.TensorProduct.map_toAlgHom, id_toAlgHom]
  exact (congrArg (σ • ·) (baseChangeMap_smul f.toAlgHom σ⁻¹ x)).trans (smul_inv_smul σ _)

end BialgHom
