/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tensor products of automorphisms that are the identity

For nonzero vector spaces `V` and `W`, the tensor product `g ⊗ h` of two linear automorphisms is
the identity of `V ⊗ W` exactly when `g` and `h` are multiplication by mutually inverse scalars
(`TensorProduct.congr_eq_refl_iff`). The proof contracts `g v ⊗ h w = v ⊗ w` against dual
vectors `φ`, `χ` with `φ v₀ = χ w₀ = 1`.
-/

public section

open Module

namespace TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- For nonzero vector spaces `V` and `W`, the tensor product `g ⊗ h` of two automorphisms is the
identity exactly when `g` and `h` are mutually inverse scalars. -/
theorem congr_eq_refl_iff [Nontrivial V] [Nontrivial W] {g : V ≃ₗ[K] V} {h : W ≃ₗ[K] W} :
    TensorProduct.congr g h = LinearEquiv.refl K (V ⊗[K] W) ↔
      ∃ a : Kˣ, (∀ v, g v = (a : K) • v) ∧ ∀ w, h w = (a : K)⁻¹ • w := by
  refine ⟨fun hgh ↦ ?_, fun ⟨a, hg, hh⟩ ↦ ?_⟩
  · have key : ∀ v w, g v ⊗ₜ[K] h w = v ⊗ₜ w := fun v w ↦ by
      simpa using congr($hgh (v ⊗ₜ w))
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K hv₀
    obtain ⟨χ, hχ⟩ := Projective.exists_dual_eq_one K hw₀
    -- Contract the first and the second factor against `φ` and `χ`.
    have hh : ∀ w, φ (g v₀) • h w = w := fun w ↦ by
      simpa [hφ] using congr(TensorProduct.lid K W (TensorProduct.map φ LinearMap.id $(key v₀ w)))
    have hg : ∀ v, χ (h w₀) • g v = v := fun v ↦ by
      simpa [hχ] using congr(TensorProduct.rid K V (TensorProduct.map LinearMap.id χ $(key v w₀)))
    set c := φ (g v₀)
    set d := χ (h w₀)
    have hc : c ≠ 0 := fun h0 ↦ hw₀ (by simpa [h0] using (hh w₀).symm)
    have hd : d ≠ 0 := fun h0 ↦ hv₀ (by simpa [h0] using (hg v₀).symm)
    have hg' : ∀ v, g v = d⁻¹ • v := fun v ↦ by
      conv_rhs => rw [← hg v]
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    have hh' : ∀ w, h w = c⁻¹ • w := fun w ↦ by
      conv_rhs => rw [← hh w]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    -- The two scalars are mutually inverse, since `v₀ ⊗ w₀ ≠ 0`.
    have hdc : d = c⁻¹ := by
      have h1 := key v₀ w₀
      rw [hg', hh', smul_tmul_smul] at h1
      have h2 := congr(TensorProduct.lid K K (TensorProduct.map φ χ $h1))
      simp only [map_smul, map_tmul, lid_tmul, hφ, hχ, smul_eq_mul, mul_one] at h2
      exact (inv_mul_eq_one₀ hd).mp h2
    refine ⟨Units.mk0 _ (inv_ne_zero hd), fun v ↦ by rw [Units.val_mk0, hg'], fun w ↦ ?_⟩
    rw [Units.val_mk0, inv_inv, hh', hdc]
  · refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w ↦ ?_)
    simp only [LinearEquiv.coe_toLinearMap, congr_tmul, LinearEquiv.refl_apply, hg, hh]
    rw [smul_tmul_smul, mul_inv_cancel₀ a.ne_zero, one_smul]

end TensorProduct
