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

/-- The determinant of the second conjugation composed after the reference conjugation is the
relative Maslov phase from the reference subspace to the second subspace. -/
theorem det_conjugationEquiv_comp_conjugationEquiv_eq_maslovPhase
    (h₀ : IsMaximalTotallyReal J L₀) (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₁.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₀.conjugationEquiv : E →ₗ⋆[ℂ] E)) = h₀.maslovPhase h₁ := by
  obtain ⟨A, hA⟩ := h₀.exists_linearEquiv_map_eq h₁
  have hmaps : Set.MapsTo (A : E →ₗ[ℂ] E) (L₀.subtype.range : Set E)
      (L₁.subtype.range : Set E) := by
    rw [Submodule.range_subtype, Submodule.range_subtype, ← hA]
    exact fun x hx ↦ Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  have hnat (v : E) : h₁.conjugationEquiv (A v) = A (h₀.conjugationEquiv v) := by
    simpa only [conjugationEquiv_apply, LinearEquiv.coe_toLinearMap] using
      L₀.subtype.conjugationOfMaximalTotallyReal_natural L₀.subtype_injective
        h₀.range_subtype L₁.subtype L₁.subtype_injective h₁.range_subtype A hmaps v
  have hcomp : (h₁.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ (h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) =
      (A : E →ₗ[ℂ] E) ∘ₗ ((h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
        (A.symm : E →ₗ[ℂ] E) ∘ₛₗ (h₀.conjugationEquiv.symm : E →ₗ⋆[ℂ] E)) := by
    ext v
    simpa only [conjugationEquiv_symm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hnat (A.symm (h₀.conjugationEquiv v))
  have hphase := (h₀.maslovPhase_congr h₁ (h₀.map_linearEquiv A) hA.symm).trans
    (h₀.maslovPhase_map A)
  rw [hcomp, LinearMap.det_comp, LinearMap.det_conjₛₗ, LinearEquiv.det_coe_symm, hphase,
    Complex.star_def, map_inv₀, div_eq_mul_inv]

/-- The determinant for the reverse composition is the inverse of the forward phase. -/
theorem det_conjugationEquiv_comp_conjugationEquiv_eq_inv_maslovPhase
    (h₀ : IsMaximalTotallyReal J L₀) (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₁.conjugationEquiv : E →ₗ⋆[ℂ] E)) = (h₀.maslovPhase h₁)⁻¹ :=
  (h₁.det_conjugationEquiv_comp_conjugationEquiv_eq_maslovPhase h₀).trans (h₀.maslovPhase_symm h₁)

/-- The reverse composition has the conjugate of the forward determinant. -/
theorem det_conjugationEquiv_comp_conjugationEquiv_eq_conj
    (h₀ : IsMaximalTotallyReal J L₀) (h₁ : IsMaximalTotallyReal J L₁) :
    LinearMap.det ((h₀.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
      (h₁.conjugationEquiv : E →ₗ⋆[ℂ] E)) =
      conj (LinearMap.det ((h₁.conjugationEquiv : E →ₗ⋆[ℂ] E) ∘ₛₗ
        (h₀.conjugationEquiv : E →ₗ⋆[ℂ] E))) := by
  rw [h₀.det_conjugationEquiv_comp_conjugationEquiv_eq_inv_maslovPhase h₁,
    h₀.det_conjugationEquiv_comp_conjugationEquiv_eq_maslovPhase h₁]
  exact Complex.inv_eq_conj (h₀.norm_maslovPhase h₁)

end IsMaximalTotallyReal

variable {E W₀ W₁ : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₁] [Module ℝ W₁]

local notation "J" => LinearMap.restrictScalars ℝ (LinearMap.lsmul ℂ E Complex.I)

/-- For two real inclusions with maximal totally real ranges, the composite of their actual
canonical involutions has determinant the relative Maslov phase of the ranges. -/
theorem _root_.LinearMap.det_conjugationOfMaximalTotallyReal_comp_conjugationOfMaximalTotallyReal
    (f₀ : W₀ →ₗ[ℝ] E) (hf₀ : Function.Injective f₀) (h₀ : IsMaximalTotallyReal J f₀.range)
    (f₁ : W₁ →ₗ[ℝ] E) (hf₁ : Function.Injective f₁) (h₁ : IsMaximalTotallyReal J f₁.range) :
    LinearMap.det (f₁.conjugationOfMaximalTotallyReal hf₁ h₁ ∘ₛₗ
      f₀.conjugationOfMaximalTotallyReal hf₀ h₀) = h₀.maslovPhase h₁ := by
  rw [← IsMaximalTotallyReal.toLinearMap_conjugationEquiv_range f₀ hf₀ h₀,
    ← IsMaximalTotallyReal.toLinearMap_conjugationEquiv_range f₁ hf₁ h₁]
  exact h₀.det_conjugationEquiv_comp_conjugationEquiv_eq_maslovPhase h₁

end TauCeti
