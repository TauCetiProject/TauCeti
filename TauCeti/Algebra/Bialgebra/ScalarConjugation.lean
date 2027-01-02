/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
import TauCeti.Algebra.TensorProduct.ScalarConj.Basic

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

/-- Conjugate a morphism of scalar-extended bialgebras by a scalar automorphism. -/
noncomputable def scalarConj (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    K ⊗[k] A →ₐc[K] K ⊗[k] B :=
  BialgHom.ofAlgHom (f.toAlgHom.scalarConj σ) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      AlgHom.scalarConj_tmul, one_smul, counit_smul, coe_toAlgHom, CoalgHomClass.counit_comp_apply]
    simp [TensorProduct.counit_tmul, Algebra.smul_def]) (by
    apply (AlgHom.liftEquiv k K A _).symm.injective
    ext a
    simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [AlgHom.scalarConj_tmul, one_smul, coe_toAlgHom, comul_smul,
      ← CoalgHomClass.map_comp_comul_apply, TauCeti.Coalgebra.baseChange_comul_tmul]
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.scalarConj_tmul, one_smul,
        coe_toAlgHom, coe_toLinearMap, TensorProduct.map_tmul, semilinearMap_apply]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])

/-- Scalar conjugation commutes with forgetting to algebra homomorphisms. -/
@[simp]
theorem scalarConj_toAlgHom (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    (f.scalarConj σ).toAlgHom = f.toAlgHom.scalarConj σ := by
  unfold scalarConj
  rfl

/-- Scalar conjugation applies the inverse automorphism on the input and the automorphism
on the output. -/
theorem scalarConj_apply (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) (x : K ⊗[k] A) :
    f.scalarConj σ x = σ • f (σ⁻¹ • x) :=
  f.toAlgHom.scalarConj_apply σ x

/-- A morphism of scalar-extended bialgebras is surjective exactly when its conjugate by a scalar
automorphism is. -/
@[simp]
theorem scalarConj_surjective_iff (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) (σ : K ≃ₐ[k] K) :
    Function.Surjective (f.scalarConj σ) ↔ Function.Surjective f := by
  rw [← coe_toAlgHom, scalarConj_toAlgHom, AlgHom.scalarConj_surjective_iff, coe_toAlgHom]

/-- Scalar conjugation acts on the values of the original algebra's elements. -/
@[simp]
theorem scalarConj_one_tmul (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) (a : A) :
    f.scalarConj σ (1 ⊗ₜ a) = σ • f (1 ⊗ₜ a) := by
  simp [scalarConj_apply]

/-- The identity scalar automorphism fixes each morphism. -/
@[simp]
theorem scalarConj_one (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) : f.scalarConj 1 = f := by
  exact BialgHom.coe_toAlgHom_injective (AlgHom.scalarConj_one f.toAlgHom)

/-- The product of scalar automorphisms acts by successive scalar conjugation. -/
theorem scalarConj_mul (σ τ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    f.scalarConj (σ * τ) = (f.scalarConj τ).scalarConj σ := by
  exact BialgHom.coe_toAlgHom_injective (AlgHom.scalarConj_mul f.toAlgHom σ τ)

/-- Scalar conjugation fixes the identity morphism. -/
@[simp]
theorem _root_.AlgEquiv.scalarConj_bialgHom_id (σ : K ≃ₐ[k] K) :
    (BialgHom.id K (K ⊗[k] A)).scalarConj σ = BialgHom.id K (K ⊗[k] A) := by
  ext x : 1
  rw [scalarConj_apply, id_apply, id_apply]
  exact smul_inv_smul σ x

/-- A morphism is fixed by scalar conjugation by `σ` exactly when it commutes with the action of
`σ` on the scalar factors. -/
theorem scalarConj_eq_self_iff (σ : K ≃ₐ[k] K) (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    f.scalarConj σ = f ↔ ∀ x, f (σ • x) = σ • f x := by
  simp only [BialgHom.ext_iff, scalarConj_apply]
  exact ⟨fun h x ↦ (h (σ • x)).symm.trans (congrArg (fun y ↦ σ • f y) (inv_smul_smul σ x)),
    fun h x ↦ (h (σ⁻¹ • x)).symm.trans (congrArg f (smul_inv_smul σ x))⟩

/-- Scalar conjugation commutes with composition of morphisms. -/
@[simp]
theorem scalarConj_comp (σ : K ≃ₐ[k] K) (g : K ⊗[k] B →ₐc[K] K ⊗[k] C)
    (f : K ⊗[k] A →ₐc[K] K ⊗[k] B) :
    (g.comp f).scalarConj σ = (g.scalarConj σ).comp (f.scalarConj σ) := by
  exact BialgHom.coe_toAlgHom_injective (AlgHom.scalarConj_comp g.toAlgHom f.toAlgHom σ)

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

/-- The scalar conjugate of a morphism `f` by `σ` is the composite of `f` with the scalar extension
of an endomorphism `γ` over the base ring exactly when, through `f`, the action of `σ` on the scalar
factor is `γ` on the elements of the original algebra. -/
theorem scalarConj_eq_comp_map_iff {σ : K ≃ₐ[k] K} {f : K ⊗[k] A →ₐc[K] K ⊗[k] B}
    {γ : A →ₐc[k] A} :
    f.scalarConj σ = f.comp (Bialgebra.TensorProduct.map (BialgHom.id K K) γ) ↔
      ∀ a, f (1 ⊗ₜ γ a) = σ • f (1 ⊗ₜ a) := by
  rw [← coe_toAlgHom_injective.eq_iff, ← (AlgHom.liftEquiv k K A _).symm.injective.eq_iff,
    AlgHom.ext_iff]
  exact forall_congr' fun a ↦ by simp [eq_comm]

end BialgHom
