/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.WeightTwoDifferential
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! # An ordinary level-one pair with nonzero descended differential -/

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
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (-2) F ∧ IsWeakForm ⊤ 2 p ∧
      ∀ (g : psl2zToPSL2R.range) (τ : ℍ),
        p (g • τ) * smulDeriv (g : PSL(2, ℝ)) τ = p τ := by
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
  have hcov (g : psl2zToPSL2R.range) (τ : ℍ) :
      p (g • τ) * smulDeriv (g : PSL(2, ℝ)) τ = p τ := by
    let b : PSL(2, ℝ) := ↑g
    have hg : b ∈ sl2zToPSL2R.range :=
      range_sl2zToPSL2R_eq_range_psl2zToPSL2R.symm ▸ g.property
    obtain ⟨a, ha⟩ := hg
    change p (b • τ) * smulDeriv b τ = p τ
    rw [← ha, UpperHalfPlane.sl2zToPSL2R_smul,
      sl2zToPSL2R_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
    have hmap (γ : SL(2, ℝ)) :
        Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.toGL γ := by
      ext i j
      simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hmap]
    have h := congrFun (hp.slash_eq a (Subgroup.mem_top _)) τ
    simpa only [ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_ofNat] using h
  exact ⟨hF, hp, hcov⟩

/-- A genuine rank-one level-one pair of weights minus two and four, with holomorphic dual. -/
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
  let p : ℍ → ℂ := F * ⇑G
  obtain ⟨hF, hp, hcov⟩ := levelOnePair_data
  let D (c : psl2zToPSL2R.range.CuspOrbit) :
      {d : psl2zToPSL2R.range.CuspDatum // d.cuspOrbit = c} :=
    ⟨cuspDatumInfty, Subsingleton.elim _ _⟩
  have hm : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 p) 0 := by
    simpa only [Subgroup.strictLevel_top, Nat.cast_one, SlashAction.slash_one] using
      hp.meromorphicAt_cuspFunction_slash 1
  have hc (c : psl2zToPSL2R.range.CuspOrbit) :
      _root_.MeromorphicAt (weightTwoCuspCoeff p (D c).val) 0 := by
    apply (((_root_.MeromorphicAt.const (1 / (2 * (Real.pi : ℂ) * I)) 0).mul hm).div
      (_root_.MeromorphicAt.id 0)).congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq₀ : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    change 1 / (2 * (Real.pi : ℂ) * I) * UpperHalfPlane.cuspFunction 1 p q / q =
      weightTwoCuspCoeff p cuspDatumInfty q
    simp [weightTwoCuspCoeff, cuspDatumInfty_width, cuspDatumInfty_scaling, smulDeriv_one,
      UpperHalfPlane.cuspFunction_of_ne_zero, hq₀]
  obtain ⟨ω, hω, hhol, hpull, _⟩ := exists_weightTwoDifferential hcov hp.mdifferentiable D hc
  obtain ⟨τ, h₄, h₆⟩ := (((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne
    one_ne_zero).and ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne
    one_ne_zero)).exists
  have hres := OneForm.sum_residue_eq_zero_of_forall_notMem (ω := ω)
    {ofCusp cuspOrbitInfty} (by
      intro x hx
      cases x with
      | ofQuotient q => exact hhol q
      | ofCusp c =>
        exact (hx (Finset.mem_singleton.mpr (congrArg ofCusp (Subsingleton.elim c _)))).elim)
  refine ⟨F, G, ω, hF, hω, hhol, hpull, by simpa only [Finset.sum_singleton] using hres,
    τ, ?_⟩
  rw [hpull]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h₄ h₆) (discriminant_ne_zero τ)) h₄

end TauCeti.ModularGroup
