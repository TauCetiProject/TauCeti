/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
import TauCeti.LinearAlgebra.Coevaluation

/-!
# Exact pairings of modules with a prescribed coevaluation

An exact pairing of `R`-modules `M` and `N` in the monoidal category `ModuleCat R` has a
coevaluation `R → M ⊗ N`, which is a tensor `θ`. This file describes the tensors that occur: they
are those for which some bilinear evaluation satisfies the two triangle identities. When `N` is
projective, they are also those for which contraction identifies the dual of `N` with `M`.

## Main results

* `ModuleCat.exists_exactPairing_coevaluation_eq_iff`: exact pairings with coevaluation `θ`, in
  terms of evaluations.
* `ModuleCat.exists_exactPairing_coevaluation_eq_iff_bijective`: the criterion by contraction.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, for dual objects and the triangle identities.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}

/-- A tensor `θ : M ⊗ N` is the coevaluation of an exact pairing in `ModuleCat R` if and only if
some linear map `N ⊗ M → R` satisfies the two triangle identities with it. -/
theorem exists_exactPairing_coevaluation_eq_iff (θ : M ⊗[R] N) :
    (∃ _ : ExactPairing M N, (η_ M N).hom (1 : R) = θ) ↔
      ∃ e : N ⊗[R] M →ₗ[R] R,
        (∀ m : M, TensorProduct.rid R M
          (e.lTensor M (TensorProduct.assoc R M N M (θ ⊗ₜ[R] m))) = m) ∧
        ∀ n : N, TensorProduct.lid R N
          (e.rTensor N ((TensorProduct.assoc R N M N).symm (n ⊗ₜ[R] θ))) = n := by
  constructor
  · rintro ⟨_, rfl⟩
    refine ⟨(ε_ M N).hom, fun m ↦ ?_, fun n ↦ ?_⟩
    · exact (LinearMap.dualTensorHom_comm_lTensor_apply (ε_ M N).hom ((η_ M N).hom 1) m).symm.trans
        (LinearMap.congr_fun (dualTensorHom_comm_lTensor_coevaluation M (Y := N)) m)
    · have h := congrArg (fun f ↦ (λ_ N).hom.hom (f.hom (n ⊗ₜ[R] (1 : R))))
        (ExactPairing.coevaluation_evaluation M N)
      simp only [hom_comp, LinearMap.comp_apply, MonoidalCategory.whiskerLeft_apply,
        hom_whiskerRight, hom_inv_associator, hom_hom_leftUnitor, hom_inv_leftUnitor,
        MonoidalCategory.rightUnitor_hom_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, one_smul] at h
      exact h
  · rintro ⟨e, h₁, h₂⟩
    -- The two triangle identities as equations of linear maps.
    have hN : (e.rTensor N ∘ₗ (TensorProduct.assoc R N M N).symm.toLinearMap) ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] N) θ).lTensor N =
          (TensorProduct.lid R N).symm.toLinearMap ∘ₗ (TensorProduct.rid R N).toLinearMap := by
      refine TensorProduct.ext' fun n r ↦ (TensorProduct.lid R N).injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
        LinearMap.toSpanSingleton_apply, TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul,
        h₂, LinearEquiv.apply_symm_apply]
    have hM : (e.lTensor M ∘ₗ (TensorProduct.assoc R M N M).toLinearMap) ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] N) θ).rTensor M =
          (TensorProduct.rid R M).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).toLinearMap := by
      refine TensorProduct.ext' fun r m ↦ (TensorProduct.rid R M).injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        LinearMap.toSpanSingleton_apply, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul',
        map_smul, h₁, LinearEquiv.apply_symm_apply]
    refine ⟨{
      coevaluation' := ofHom (LinearMap.toSpanSingleton R (M ⊗[R] N) θ)
      evaluation' := ofHom e
      coevaluation_evaluation' := hom_ext ?_
      evaluation_coevaluation' := hom_ext ?_ }, LinearMap.toSpanSingleton_apply_one R _ θ⟩
    · simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_inv_associator, hom_ofHom,
        hom_hom_rightUnitor, hom_inv_leftUnitor]
      exact hN
    · simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_hom_associator, hom_ofHom,
        hom_hom_leftUnitor, hom_inv_rightUnitor]
      exact hM

/-- **The unit of a duality of modules is detected by contraction.** For a projective module `N`,
a tensor `θ : M ⊗ N` is the coevaluation of an exact pairing in `ModuleCat R` if and only if
`φ ↦ (id ⊗ φ) θ` is a bijection from the dual of `N` to `M`. -/
theorem exists_exactPairing_coevaluation_eq_iff_bijective [Module.Projective R N]
    (θ : M ⊗[R] N) :
    (∃ _ : ExactPairing M N, (η_ M N).hom (1 : R) = θ) ↔
      Function.Bijective (fun φ : Module.Dual R N ↦ LinearMap.tensorComponent φ θ) :=
  (exists_exactPairing_coevaluation_eq_iff θ).trans
    (TensorProduct.bijective_tensorComponent_iff_exists_evaluation θ).symm

end ModuleCat
