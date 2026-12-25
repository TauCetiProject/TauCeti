/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.WeightTwoDifferential.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne.WeightTwoDifferential
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# An ordinary level-one pair with nonzero descended differential

The weak form F = E₄E₆/Δ of weight −2 pairs with the modular form G = E₄ of weight 4.
Their product descends to a nonzero meromorphic differential, holomorphic in the interior,
whose residue at the unique modular cusp vanishes.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm
  MulAction TauCeti.RiemannSurface Topology UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.ModularGroup

open _root_.Subgroup.CompactifiedQuotient

private theorem levelOnePair_data :
    let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
    let G := E₄
    let p : ℍ → ℂ := F * ⇑G
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (-2) F ∧ IsWeakForm ⊤ 2 p := by
  let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
  let G := E₄
  let p : ℍ → ℂ := F * ⇑G
  have top_le : (⊤ : Subgroup SL(2, ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤ 𝒮ℒ :=
    Subgroup.map_le_range _ _
  have hG : IsWeakForm ⊤ 4 (G : ℍ → ℂ) :=
    ModularFormClass.isWeakForm (Γ := ⊤) (E₄.restrict top_le)
  have hE₆ : IsWeakForm ⊤ 6 (E₆ : ℍ → ℂ) :=
    ModularFormClass.isWeakForm (Γ := ⊤) (E₆.restrict top_le)
  have hF : IsWeakForm ⊤ (-2) F :=
    (hG.mul hE₆).div isWeakForm_discriminant discriminant_ne_zero
  have hp : IsWeakForm ⊤ 2 p := hF.mul hG
  exact ⟨hF, hp⟩

/-- A weak form of weight −2 and a modular form of weight 4 have a product that descends to a
nonzero meromorphic differential, holomorphic in the interior, with zero residue at infinity. -/
theorem exists_weakFormPair_nonzeroDifferential :
    ∃ (F : ℍ → ℂ) (G : ModularForm 𝒮ℒ 4)
      (ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient),
      IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (-2) F ∧
      (∀ x, ω.MeromorphicAt x) ∧
      (∀ q : orbitRel.Quotient psl2zToPSL2R.range ℍ, ω.HolomorphicAt (ofQuotient q)) ∧
      pullbackCoeff ω = (fun τ ↦ F τ * G τ) ∧
      ω.residue (ofCusp cuspOrbitInfty) = 0 ∧
      ∃ τ, pullbackCoeff ω τ ≠ 0 := by
  classical
  let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
  let G := E₄
  obtain ⟨hF, hp⟩ := levelOnePair_data
  obtain ⟨ω, hω, hhol, hpull, _⟩ := hp.exists_weightTwoDifferential
  obtain ⟨τ, h₄, h₆⟩ := (((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne
    one_ne_zero).and ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne
    one_ne_zero)).exists
  refine ⟨F, G, ω, hF, hω, hhol, hpull, residue_infty_eq_zero ω hhol,
    τ, ?_⟩
  rw [hpull]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h₄ h₆) (discriminant_ne_zero τ)) h₄

end TauCeti.ModularGroup
