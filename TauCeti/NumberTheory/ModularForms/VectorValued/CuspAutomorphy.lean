/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Actual
public import Mathlib.NumberTheory.ModularForms.Cusps

/-!
# Cusp automorphy

This file relates normalized cusp coordinates to integral lifts of effective modular actions.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open UpperHalfPlane
open Matrix SpecialLinearGroup GeneralLinearGroup OnePoint
open scoped MatrixGroups

public noncomputable section

/-- A chosen integral lift in the original subgroup of an element of its
effective projective image. -/
def effectiveLift {G : Subgroup SL(2, ℤ)} (g : effectiveGroup G) : G :=
  ⟨Classical.choose g.property, (Classical.choose_spec g.property).1⟩

theorem sl2zToPSL2R_effectiveLift {G : Subgroup SL(2, ℤ)}
    (g : effectiveGroup G) :
    sl2zToPSL2R (effectiveLift g : SL(2, ℤ)) = (g : PSL(2, ℝ)) :=
  (Classical.choose_spec g.property).2

/-- In a normalized cusp scaling coordinate, automorphy under the chosen
integral lift of the primitive cusp generator becomes translation by the
positive cusp width. -/
theorem cusp_scaled_translation_automorphy
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : ℍ → V)
    (haut : ∀ γ : G, ∀ τ : ℍ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (D : (effectiveGroup G).CuspDatum) :
    let γ := effectiveLift D.generator
    let H : ℍ → V := fun z => F (D.scaling⁻¹ • z)
    ∀ z, H (D.width +ᵥ z) = ρ γ (H z) := by
  dsimp only
  intro z
  have htransition :=
    TauCeti.Subgroup.CuspDatum.scaling_smul_generator_zpow D (1 : ℤ)
      (D.scaling⁻¹ • z)
  have hcoord :
      D.scaling⁻¹ • (D.width +ᵥ z) =
        (D.generator : PSL(2, ℝ)) • (D.scaling⁻¹ • z) := by
    calc
      D.scaling⁻¹ • (D.width +ᵥ z) =
          D.scaling⁻¹ •
            (D.scaling • (D.generator ^ (1 : ℤ) • (D.scaling⁻¹ • z))) := by
              rw [htransition]
              simp
      _ = (D.generator : PSL(2, ℝ)) • (D.scaling⁻¹ • z) := by
        simp [Subgroup.smul_def]
  rw [hcoord, ← sl2zToPSL2R_effectiveLift D.generator,
    UpperHalfPlane.sl2zToPSL2R_smul]
  exact haut (effectiveLift D.generator) (D.scaling⁻¹ • z)

/-- Every effective modular cusp admits a normalized datum whose scaling is the
projective image of an integral matrix. -/
theorem exists_integral_scaling_cuspDatum
    {G : Subgroup SL(2, ℤ)} (D : (effectiveGroup G).CuspDatum) :
    ∃ g : SL(2, ℤ), ∃ E : (effectiveGroup G).CuspDatum,
      E.cusp = D.cusp ∧ E.cuspOrbit = D.cuspOrbit ∧
        E.scaling = sl2zToPSL2R g := by
  let a : SL(2, ℤ) := effectiveLift D.generator
  have hpar : (mapGL ℝ a).IsParabolic := by
    have hp := D.isParabolic_generator
    rw [← sl2zToPSL2R_effectiveLift D.generator,
      sl2zToPSL2R_apply,
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff] at hp
    exact hp
  have hfix : mapGL ℝ a • D.cusp = D.cusp := by
    calc
      mapGL ℝ a • D.cusp =
          sl2zToPSL2R a • D.cusp :=
        (TauCeti.sl2zToPSL2R_smul_eq_mapGL_smul a D.cusp).symm
      _ = (D.generator : PSL(2, ℝ)) • D.cusp := by
        rw [sl2zToPSL2R_effectiveLift D.generator]
      _ = D.cusp := by
        exact MulAction.mem_stabilizer_iff.mp D.generator_mem_stabilizer
  have hc : IsCusp D.cusp 𝒮ℒ :=
    ⟨mapGL ℝ a, ⟨a, rfl⟩, hpar, hfix⟩
  obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
  have hσ : sl2zToPSL2R (g⁻¹) • D.cusp = ∞ := by
    calc
      sl2zToPSL2R (g⁻¹) • D.cusp =
          mapGL ℝ (g⁻¹) • D.cusp :=
        TauCeti.sl2zToPSL2R_smul_eq_mapGL_smul g⁻¹ D.cusp
      _ = mapGL ℝ (g⁻¹) • (mapGL ℝ g • ∞) := by rw [hg]
      _ = ∞ := by simp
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
    {G : Subgroup SL(2, ℤ)} (E : (effectiveGroup G).CuspDatum)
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
