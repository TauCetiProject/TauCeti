/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate

/-!
# Cusp automorphy

This file relates normalized cusp coordinates to integral lifts of effective modular actions.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open UpperHalfPlane
open Matrix SpecialLinearGroup GeneralLinearGroup OnePoint
open scoped MatrixGroups

public noncomputable section

/-- A chosen integral lift in the original subgroup of an element of its projective image: the
right inverse `Function.surjInv` of the surjection `G → G.map sl2zToPSL2R`. -/
def effectiveLift {G : Subgroup SL(2, ℤ)} (g : G.map sl2zToPSL2R) : G :=
  Function.surjInv (sl2zToPSL2R.subgroupMap_surjective G) g

theorem sl2zToPSL2R_effectiveLift {G : Subgroup SL(2, ℤ)} (g : G.map sl2zToPSL2R) :
    sl2zToPSL2R (effectiveLift g : SL(2, ℤ)) = (g : PSL(2, ℝ)) :=
  congrArg Subtype.val (Function.rightInverse_surjInv (sl2zToPSL2R.subgroupMap_surjective G) g)

/-- In a normalized cusp scaling coordinate, automorphy under the chosen
integral lift of the primitive cusp generator becomes translation by the
positive cusp width. -/
theorem cusp_scaled_translation_automorphy
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : ℍ → V)
    (haut : ∀ γ : G, ∀ τ : ℍ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (D : (G.map sl2zToPSL2R).CuspDatum) :
    let γ := effectiveLift D.generator
    let H : ℍ → V := fun z => F (D.scaling⁻¹ • z)
    ∀ z, H (D.width +ᵥ z) = ρ γ (H z) := by
  intro γ H z
  simp only [H, γ]
  rw [TauCeti.Subgroup.CuspDatum.inv_smul_width_vadd, ← sl2zToPSL2R_effectiveLift D.generator,
    UpperHalfPlane.sl2zToPSL2R_smul]
  exact haut (effectiveLift D.generator) (D.scaling⁻¹ • z)

/-- Every cusp of the projective image of a subgroup of `SL(2, ℤ)` admits a normalized datum
whose scaling is the projective image of an integral matrix. -/
theorem exists_integral_scaling_cuspDatum
    {G : Subgroup SL(2, ℤ)} (D : (G.map sl2zToPSL2R).CuspDatum) :
    ∃ g : SL(2, ℤ), ∃ E : (G.map sl2zToPSL2R).CuspDatum,
      E.cusp = D.cusp ∧ E.cuspOrbit = D.cuspOrbit ∧
        E.scaling = sl2zToPSL2R g := by
  have hc : IsCusp D.cusp 𝒮ℒ := (TauCeti.ModularGroup.isCuspPoint_iff_isCusp D.cusp).1
    (D.isCuspPoint.mono G.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
  obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
  have hσ : sl2zToPSL2R (g⁻¹) • D.cusp = ∞ := by
    rw [TauCeti.sl2zToPSL2R_smul_eq_mapGL_smul, hg, map_inv, inv_smul_smul]
  obtain ⟨E, hEc, hEs⟩ := D.isCuspPoint.exists_cuspDatum hσ
  refine ⟨g⁻¹, E, hEc, ?_, hEs⟩
  apply (E.cuspOrbit_eq_iff D).2
  rw [hEc]
  exact MulAction.mem_orbit_self D.cusp

/-- Boundedness at every integral translate supplies boundedness in an
integral cusp scaling coordinate. -/
theorem isBoundedAtImInfty_inv_integral_scaling
    {V : Type*} [NormedAddCommGroup V]
    {F : ℍ → V} (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    {G : Subgroup SL(2, ℤ)} (E : (G.map sl2zToPSL2R).CuspDatum)
    (g : SL(2, ℤ)) (hEs : E.scaling = sl2zToPSL2R g) :
    IsBoundedAtImInfty (fun z => F (E.scaling⁻¹ • z)) := by
  obtain ⟨C, hC⟩ := hbdd g⁻¹
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨C, A, fun z hz => ?_⟩
  rw [hEs, ← map_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  exact hA z hz

end

end TauCetiRoadmap.VectorValuedModularFunctions
