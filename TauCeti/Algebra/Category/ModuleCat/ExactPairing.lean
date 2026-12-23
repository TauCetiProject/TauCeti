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

import TauCeti.LinearAlgebra.TensorProduct.Duality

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
    · have h := congrArg (fun f ↦ (ρ_ M).hom.hom (f.hom ((1 : R) ⊗ₜ[R] m)))
        (ExactPairing.evaluation_coevaluation M N)
      simp only [hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply,
        MonoidalCategory.leftUnitor_hom_apply, one_smul] at h
      exact h
    · have h := congrArg (fun f ↦ (λ_ N).hom.hom (f.hom (n ⊗ₜ[R] (1 : R))))
        (ExactPairing.coevaluation_evaluation M N)
      simp only [hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply,
        MonoidalCategory.rightUnitor_hom_apply, one_smul] at h
      exact h
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨{
      coevaluation' := ofHom (LinearMap.toSpanSingleton R (M ⊗[R] N) θ)
      evaluation' := ofHom e
      coevaluation_evaluation' := ?_
      evaluation_coevaluation' := ?_ }, LinearMap.toSpanSingleton_apply_one R _ θ⟩
    · refine hom_ext (TensorProduct.ext' fun n r ↦ (TensorProduct.lid R N).injective ?_)
      -- The composites in `ModuleCat R` are the corresponding linear maps by definition.
      change TensorProduct.lid R N (e.rTensor N ((TensorProduct.assoc R N M N).symm
        (n ⊗ₜ[R] (r • θ)))) = TensorProduct.lid R N ((TensorProduct.lid R N).symm (r • n))
      rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, h₂,
        LinearEquiv.apply_symm_apply]
    · refine hom_ext (TensorProduct.ext' fun r m ↦ (TensorProduct.rid R M).injective ?_)
      -- The composites in `ModuleCat R` are the corresponding linear maps by definition.
      change TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M
        ((r • θ) ⊗ₜ[R] m))) = TensorProduct.rid R M ((TensorProduct.rid R M).symm (r • m))
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, h₁,
        LinearEquiv.apply_symm_apply]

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
