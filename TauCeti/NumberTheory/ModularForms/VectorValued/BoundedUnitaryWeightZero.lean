/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Actual
public import TauCeti.NumberTheory.ModularForms.QExpansion.ScalarCuspExtension
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspVector
public import TauCeti.NumberTheory.ModularForms.VectorValued.UnitaryEigenbasis
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspAutomorphy
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspMonodromy

/-!
# Bounded unitary weight-zero forms

This file proves constancy of bounded weight-zero vector-valued modular forms with unitary action.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open UpperHalfPlane Subgroup CompactifiedQuotient
open scoped Manifold InnerProductSpace MatrixGroups ContDiff

public noncomputable section

/-- Once the invariant norm has a maximizing interior lift, the vector-valued
holomorphic map is constant.  This is the exact maximum-modulus step used by
`bounded_unitary_weight_zero_is_invariant_constant`; compactification and cusp
extension are deliberately kept out of this lemma. -/
theorem eq_const_of_norm_le_at
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (F : ℍ → V) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (τ₀ : ℍ) (hmax : ∀ τ, ‖F τ‖ ≤ ‖F τ₀‖) :
    ∀ τ, F τ = F τ₀ := by
  let f : ℍ → ℂ := fun τ ↦ ⟪F τ₀, F τ⟫_ℂ
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    exact (mdifferentiable_const (c := innerSL ℂ (F τ₀))).clm_apply hol
  have hfmax : ∀ τ, ‖f τ‖ ≤ ‖f τ₀‖ := fun τ ↦ by
    calc
      ‖f τ‖ = ‖⟪F τ₀, F τ⟫_ℂ‖ := rfl
      _ ≤ ‖F τ₀‖ * ‖F τ‖ := norm_inner_le_norm _ _
      _ ≤ ‖F τ₀‖ * ‖F τ₀‖ :=
        mul_le_mul_of_nonneg_left (hmax τ) (norm_nonneg _)
      _ = ‖⟪F τ₀, F τ₀⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [pow_two]
      _ = ‖f τ₀‖ := rfl
  have hfconst := hf.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm
    (U := Set.univ) isPreconnected_univ isOpen_univ (Set.mem_univ τ₀)
    (fun _ _ ↦ hfmax _)
  intro τ
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (hmax τ)
  have hinner : ⟪F τ₀, F τ⟫_ℂ = ⟪F τ₀, F τ₀⟫_ℂ := by
    change f τ = f τ₀
    exact hfconst (Set.mem_univ τ)
  rw [← inner_conj_symm, starRingEnd_apply, RCLike.star_def, RCLike.conj_re, hinner]
  exact inner_self_eq_norm_sq (F τ₀)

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
    have hmax : ∀ τ, ‖F τ‖ ≤ ‖F τ₀‖ := by
      intro τ
      calc
        ‖F τ‖ = fbar (ofQuotient (Quotient.mk _ τ)) :=
          (hinterior τ).symm
        _ ≤ fbar (ofQuotient (Quotient.mk _ τ₀)) := hq _
        _ = ‖F τ₀‖ := hinterior τ₀
    have hconst := eq_const_of_norm_le_at F hol τ₀ hmax
    refine ⟨F τ₀, hconst, ?_⟩
    intro γ
    calc
      ρ γ (F τ₀) = F ((γ : SL(2, ℤ)) • τ₀) := (haut γ τ₀).symm
      _ = F τ₀ := hconst _
  · obtain ⟨C, hC⟩ := hCusp
    let E := D C
    let H : UpperHalfPlane → V := fun z => F (E.scaling⁻¹ • z)
    have hHtrans : ∀ z, H (E.width +ᵥ z) =
        ρ (effectiveLift E.generator) (H z) :=
      cusp_scaled_translation_automorphy ρ F haut E
    have hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H := by
      exact hol.comp <|
        (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) E.scaling⁻¹).mdifferentiable
          (by simp)
    have hHlim : Filter.Tendsto H atImInfty (nhds (v C)) := hv C
    have hHmax : ∀ z, ‖H z‖ ≤ ‖v C‖ := by
      intro z
      calc
        ‖H z‖ = fbar (ofQuotient (Quotient.mk _ (E.scaling⁻¹ • z))) :=
          (hinterior (E.scaling⁻¹ • z)).symm
        _ ≤ fbar (ofCusp C) := hC _
        _ = ‖v C‖ := hcuspval C
    have hHconst := eq_const_of_cusp_limit_max
      (ρ (effectiveLift E.generator)) E.width_pos H hHtrans hHhol
      (v C) hHlim hHmax
    have hconst : ∀ τ, F τ = v C := by
      intro τ
      have hz := hHconst (E.scaling • τ)
      simpa only [H, inv_smul_smul] using hz
    refine ⟨v C, hconst, ?_⟩
    intro γ
    calc
      ρ γ (v C) = ρ γ (F (Classical.choice inferInstance)) := by
        rw [hconst (Classical.choice inferInstance)]
      _ = F ((γ : SL(2, ℤ)) • (Classical.choice inferInstance)) :=
        (haut γ (Classical.choice inferInstance)).symm
      _ = v C := hconst _

end

end TauCetiRoadmap.VectorValuedModularFunctions
