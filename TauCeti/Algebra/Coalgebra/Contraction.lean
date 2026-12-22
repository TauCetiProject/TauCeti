/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Contraction of a coassociative coproduct

Applying a linear functional to one factor of a coassociative coproduct gives an
endomorphism that can also be applied in that factor after taking the coproduct.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Contracting the first tensor factor commutes with a coassociative coproduct, acting on
the first factor of the resulting tensor. -/
theorem comp_lid_rTensor_of_coassoc (Δ : M →ₗ[R] M ⊗[R] M)
    (hΔ : ∀ x, TensorProduct.assoc R M M M (Δ.rTensor M (Δ x)) = Δ.lTensor M (Δ x))
    (f : M →ₗ[R] R) :
    let d := (TensorProduct.lid R M).toLinearMap ∘ₗ f.rTensor M ∘ₗ Δ
    Δ ∘ₗ d = d.rTensor M ∘ₗ Δ := by
  let c := (TensorProduct.lid R M).toLinearMap ∘ₗ f.rTensor M
  let g := (TensorProduct.lid R (M ⊗[R] M)).toLinearMap ∘ₗ f.rTensor (M ⊗[R] M)
  have reassoc : g ∘ₗ (TensorProduct.assoc R M M M).toLinearMap = c.rTensor M := by
    apply TensorProduct.ext_threefold
    intro a b d
    simp [g, c, TensorProduct.smul_tmul']
  refine LinearMap.ext fun x => ?_
  calc
    Δ (c (Δ x)) = g (Δ.lTensor M (Δ x)) := by
      simp only [g, c, comp_apply, LinearEquiv.coe_toLinearMap,
        ← lTensor_rTensor_comm f Δ, lid_lTensor_apply]
    _ = g (TensorProduct.assoc R M M M (Δ.rTensor M (Δ x))) := by rw [hΔ]
    _ = _ := by
      rw [← LinearEquiv.coe_toLinearMap, ← comp_apply, reassoc, ← rTensor_comp_apply]
      simp only [c, comp_assoc, comp_apply]

/-- Contracting the second tensor factor commutes with a coassociative coproduct, acting on
the second factor of the resulting tensor. -/
theorem comp_rid_lTensor_of_coassoc (Δ : M →ₗ[R] M ⊗[R] M)
    (hΔ : ∀ x, TensorProduct.assoc R M M M (Δ.rTensor M (Δ x)) = Δ.lTensor M (Δ x))
    (f : M →ₗ[R] R) :
    let d := (TensorProduct.rid R M).toLinearMap ∘ₗ f.lTensor M ∘ₗ Δ
    Δ ∘ₗ d = d.lTensor M ∘ₗ Δ := by
  refine LinearMap.ext fun x => ?_
  have h := (TensorProduct.assoc R M M M).symm_apply_eq.mpr (hΔ x).symm
  have hc := congrArg (tensorComponent (M := M ⊗[R] M) f) h
  simp only [tensorComponent_assoc_symm, tensorComponent_rTensor] at hc
  simpa only [tensorComponent_def, comp_apply, lTensor_comp_apply, comp_assoc] using hc.symm

end LinearMap
