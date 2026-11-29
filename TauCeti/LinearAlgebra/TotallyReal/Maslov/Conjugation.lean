/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Phase
import TauCeti.LinearAlgebra.Determinant.Semilinear

/-!
# Maslov phase as a determinant of real-form conjugations

If two maximal totally real subspaces are related by the complex-linear equivalence `A`, their
canonical conjugations satisfy `K₁ = A ∘ K₀ ∘ A⁻¹`. Thus the complex determinant of `K₁ ∘ K₀`
is `det A / conj (det A)`, the relative Maslov phase in the order from the reference subspace
to the second subspace. Reversing the order inverts that phase.
-/

public noncomputable section

open scoped ComplexConjugate

namespace TauCeti

namespace IsMaximalTotallyReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

local notation "J" => LinearMap.restrictScalars ℝ (LinearMap.lsmul ℂ E Complex.I)

variable {L₀ L₁ : Submodule ℝ E}

/-- Conjugation fixing a maximal totally real subspace, as a conjugate-linear equivalence.
Its underlying map is the canonical conjugation of the subspace inclusion. -/
def conjugationEquiv (hL : IsMaximalTotallyReal J L₀) : E ≃ₗ⋆[ℂ] E :=
  let h := (Submodule.range_subtype L₀).symm ▸ hL
  LinearEquiv.ofInvolutive
    (L₀.subtype.conjugationOfMaximalTotallyReal L₀.subtype_injective h)
    (L₀.subtype.conjugationOfMaximalTotallyReal_involutive L₀.subtype_injective h)

@[simp]
theorem toLinearMap_conjugationEquiv (hL : IsMaximalTotallyReal J L₀) :
    (hL.conjugationEquiv : E →ₗ⋆[ℂ] E) =
      L₀.subtype.conjugationOfMaximalTotallyReal L₀.subtype_injective
        ((Submodule.range_subtype L₀).symm ▸ hL) :=
  (rfl)

@[simp]
theorem conjugationEquiv_symm (hL : IsMaximalTotallyReal J L₀) :
    hL.conjugationEquiv.symm = hL.conjugationEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The determinant of the second conjugation composed after the reference conjugation is the
relative Maslov phase from the reference subspace to the second subspace. -/
theorem det_conjugationEquiv_comp (h₀ : IsMaximalTotallyReal J L₀)
    (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₁.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₀.conjugationEquiv : E →ₗ⋆[ℂ] E)) = h₀.maslovPhase h₁ := by
  obtain ⟨A, hA⟩ := h₀.exists_linearEquiv_map_eq h₁
  let K₀ := h₀.conjugationEquiv
  let K₁ := h₁.conjugationEquiv
  have hmaps : Set.MapsTo (A : E →ₗ[ℂ] E) (L₀.subtype.range : Set E)
      (L₁.subtype.range : Set E) := by
    rw [Submodule.range_subtype, Submodule.range_subtype, ← hA]
    exact fun x hx ↦ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hnat (v : E) : K₁ (A v) = A (K₀ v) :=
    L₀.subtype.conjugationOfMaximalTotallyReal_natural L₀.subtype_injective
      ((Submodule.range_subtype L₀).symm ▸ h₀) L₁.subtype L₁.subtype_injective
      ((Submodule.range_subtype L₁).symm ▸ h₁) A hmaps v
  have hcomp : (K₁ : E →ₗ⋆[ℂ] E) ∘ₛₗ (K₀ : E →ₗ⋆[ℂ] E) =
      (A : E →ₗ[ℂ] E) ∘ₗ ((K₀ : E →ₗ⋆[ℂ] E) ∘ₛₗ (A.symm : E →ₗ[ℂ] E) ∘ₛₗ
        (K₀.symm : E →ₗ⋆[ℂ] E)) := by
    ext v
    simpa only [K₀, conjugationEquiv_symm, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using hnat (A.symm (K₀ v))
  have hdetInv : LinearMap.det (A.symm : E →ₗ[ℂ] E) =
      (LinearMap.det (A : E →ₗ[ℂ] E))⁻¹ :=
    eq_inv_of_mul_eq_one_left A.det_symm_mul_det
  have hphase := (h₀.maslovPhase_congr h₁ (h₀.map_linearEquiv A) hA.symm).trans
    (h₀.maslovPhase_map A)
  change LinearMap.det ((K₁ : E →ₗ⋆[ℂ] E) ∘ₛₗ (K₀ : E →ₗ⋆[ℂ] E)) = _
  rw [hcomp, LinearMap.det_comp, LinearMap.det_conjₛₗ, hdetInv, hphase, Complex.star_def,
    map_inv₀, div_eq_mul_inv]

/-- The determinant for the reverse composition is the inverse of the forward phase. -/
theorem det_conjugationEquiv_comp_rev (h₀ : IsMaximalTotallyReal J L₀)
    (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₁.conjugationEquiv : E →ₗ⋆[ℂ] E)) = (h₀.maslovPhase h₁)⁻¹ :=
  (h₁.det_conjugationEquiv_comp h₀).trans (h₀.maslovPhase_symm h₁)

/-- The reverse composition has the conjugate of the forward determinant. -/
theorem det_conjugationEquiv_comp_rev_eq_conj (h₀ : IsMaximalTotallyReal J L₀)
    (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₁.conjugationEquiv : E →ₗ⋆[ℂ] E)) =
      conj (LinearMap.det ((h₁.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
        (h₀.conjugationEquiv : E →ₗ⋆[ℂ] E))) := by
  rw [h₀.det_conjugationEquiv_comp_rev h₁, h₀.det_conjugationEquiv_comp h₁]
  exact Complex.inv_eq_conj (h₀.norm_maslovPhase h₁)

/-- The subspace conjugation is the canonical map obtained from any injective real presentation
of that subspace. -/
theorem toLinearMap_conjugationEquiv_range {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : W →ₗ[ℝ] E) (hf : Function.Injective f) (h : IsMaximalTotallyReal J f.range) :
    (h.conjugationEquiv : E →ₗ⋆[ℂ] E) = f.conjugationOfMaximalTotallyReal hf h := by
  rw [toLinearMap_conjugationEquiv]
  exact f.range.subtype.conjugationOfMaximalTotallyReal_congr_range f.range.subtype_injective
    ((Submodule.range_subtype f.range).symm ▸ h) f hf h (Submodule.range_subtype _)

end IsMaximalTotallyReal

variable {E W₀ W₁ : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₁] [Module ℝ W₁]

local notation "J" => LinearMap.restrictScalars ℝ (LinearMap.lsmul ℂ E Complex.I)

/-- For two real inclusions with maximal totally real ranges, the composite of their actual
canonical involutions has determinant the relative Maslov phase of the ranges. -/
theorem _root_.LinearMap.det_conjugationOfMaximalTotallyReal_comp
    (f₀ : W₀ →ₗ[ℝ] E) (hf₀ : Function.Injective f₀) (h₀ : IsMaximalTotallyReal J f₀.range)
    (f₁ : W₁ →ₗ[ℝ] E) (hf₁ : Function.Injective f₁) (h₁ : IsMaximalTotallyReal J f₁.range) :
    LinearMap.det (f₁.conjugationOfMaximalTotallyReal hf₁ h₁ ∘ₛₗ
      f₀.conjugationOfMaximalTotallyReal hf₀ h₀) = h₀.maslovPhase h₁ := by
  rw [← IsMaximalTotallyReal.toLinearMap_conjugationEquiv_range f₀ hf₀ h₀,
    ← IsMaximalTotallyReal.toLinearMap_conjugationEquiv_range f₁ hf₁ h₁]
  exact h₀.det_conjugationEquiv_comp h₁

end TauCeti
