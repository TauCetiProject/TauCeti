/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Actual
public import TauCeti.NumberTheory.ModularForms.QExpansion.CuspExtension
public import TauCeti.NumberTheory.ModularForms.VectorValued.Cusp.Vector
public import TauCeti.NumberTheory.ModularForms.VectorValued.UnitaryEigenbasis
public import TauCeti.NumberTheory.ModularForms.VectorValued.Cusp.Automorphy
public import TauCeti.NumberTheory.ModularForms.VectorValued.Cusp.Monodromy

/-!
# Bounded unitary weight-zero forms

This file proves constancy of bounded weight-zero vector-valued modular forms with unitary action.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open UpperHalfPlane Subgroup CompactifiedQuotient
open scoped Manifold InnerProductSpace MatrixGroups ContDiff

public noncomputable section

/-- A bounded holomorphic weight-zero vector-valued modular function with
unitary multiplier is constant, and its value is multiplier-invariant. -/
theorem bounded_unitary_weight_zero_is_invariant_constant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    {G : Subgroup SL(2, ℤ)} [G.FiniteIndex]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ τ in atImInfty, ‖F (g • τ)‖ ≤ C) :
    ∃ v : V, (∀ τ, F τ = v) ∧ ∀ γ : G, ρ γ v = v := by
  suffices hconst : ∃ v : V, ∀ τ, F τ = v by
    obtain ⟨v, hv⟩ := hconst
    refine ⟨v, hv, fun γ ↦ ?_⟩
    calc
      ρ γ v = ρ γ (F UpperHalfPlane.I) := by rw [hv]
      _ = F ((γ : SL(2, ℤ)) • UpperHalfPlane.I) := (haut γ _).symm
      _ = v := hv _
  let f : UpperHalfPlane → ℝ := fun z => ‖F z‖
  have hinv : ∀ g : effectiveGroup G, ∀ z, f (g • z) = f z := by
    intro g z
    change ‖F ((g : PSL(2, ℝ)) • z)‖ = ‖F z‖
    rw [← sl2zToPSL2R_effectiveLift g, UpperHalfPlane.sl2zToPSL2R_smul, haut]
    exact (ρ (effectiveLift g)).norm_map (F z)
  have hcont : Continuous f := continuous_norm.comp hol.continuous
  have hcusp := fun C =>
    exists_norm_limit_at_effective_cusp ρ F hol haut hbdd C
  choose D v hDC hv hnorm using hcusp
  obtain ⟨fbar, hfbar, hinterior, hcuspval⟩ :=
    exists_actual_continuous_extension G f hinv hcont (fun C => ‖v C‖)
      (fun C => ⟨D C, hDC C, hnorm C⟩)
  rcases exists_actual_interior_or_cusp_maximum G fbar hfbar with
    hInterior | hCusp
  · obtain ⟨q, hq⟩ := hInterior
    obtain ⟨τ₀, rfl⟩ := Quotient.exists_rep q
    have hmax : ∀ τ, ‖F τ‖ ≤ ‖F τ₀‖ := fun τ ↦
      (hinterior τ).symm.trans_le ((hq _).trans_eq (hinterior τ₀))
    have : InnerProductSpaceable V := InnerProductSpace.toInnerProductSpaceable (𝕜 := ℂ)
    have hconst : ∀ τ, F τ = F τ₀ := fun τ ↦
      hol.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm (U := Set.univ)
        isPreconnected_univ isOpen_univ (Set.mem_univ τ₀) (fun τ _ ↦ hmax τ) (Set.mem_univ τ)
    exact ⟨F τ₀, hconst⟩
  · obtain ⟨C, hC⟩ := hCusp
    let H : UpperHalfPlane → V := fun z => F ((D C).scaling⁻¹ • z)
    have hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H := hol.comp <|
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) (D C).scaling⁻¹).mdifferentiable (by simp)
    have hHconst := eq_const_of_cusp_limit_max (ρ (effectiveLift (D C).generator))
      (D C).width_pos.ne' H (cusp_scaled_translation_automorphy ρ F haut (D C)) hHhol (v C) (hv C)
      fun z ↦ (hinterior _).symm.trans_le ((hC _).trans_eq (hcuspval C))
    refine ⟨v C, fun τ ↦ ?_⟩
    simpa only [H, inv_smul_smul] using hHconst ((D C).scaling • τ)

end

end TauCetiRoadmap.VectorValuedModularFunctions
