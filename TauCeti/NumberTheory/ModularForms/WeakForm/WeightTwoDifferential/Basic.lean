/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.WeightTwoDifferential
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne.WeightTwoDifferential
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# Actual level-one differentials from weak weight-two forms

Slash invariance becomes weight-two covariance under the image in PSL₂(ℝ). Meromorphy at the
canonical cusp supplies the general descent theorem with its normalized cusp coefficient.
The resulting one-form is meromorphic everywhere and holomorphic in the interior, so it can
be used with the residue theorem.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm
  MulAction TauCeti.RiemannSurface Topology UpperHalfPlane
open scoped Manifold MatrixGroups
open TauCeti.ModularGroup Subgroup.CompactifiedQuotient

namespace TauCeti.IsWeakForm

/-- A level-one weak weight-two form determines an actual meromorphic differential on the
compactified quotient, holomorphic in the interior, with its normalized cusp coefficients. -/
theorem exists_weightTwoDifferential {f : ℍ → ℂ}
    (hf : IsWeakForm (⊤ : Subgroup SL(2, ℤ)) 2 f) :
    ∃ ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient,
      (∀ x, ω.MeromorphicAt x) ∧
      (∀ q : orbitRel.Quotient psl2zToPSL2R.range ℍ, ω.HolomorphicAt (ofQuotient q)) ∧
      pullbackCoeff ω = f ∧
      ∀ D : psl2zToPSL2R.range.CuspDatum,
        ω.coeff (cuspChart D le_rfl) =ᶠ[𝓝[≠] 0] weightTwoCuspCoeff f D := by
  classical
  have hcov (g : psl2zToPSL2R.range) (τ : ℍ) :
      f (g • τ) * smulDeriv (g : PSL(2, ℝ)) τ = f τ := by
    let b : PSL(2, ℝ) := ↑g
    have hg : b ∈ sl2zToPSL2R.range :=
      range_sl2zToPSL2R_eq_range_psl2zToPSL2R.symm ▸ g.property
    obtain ⟨a, ha⟩ := hg
    -- Expose the effective-group action to apply the lift and derivative identities.
    change f (b • τ) * smulDeriv b τ = f τ
    rw [← ha, UpperHalfPlane.sl2zToPSL2R_smul,
      sl2zToPSL2R_apply, Matrix.SpecialLinearGroup.smulDeriv_coe]
    rw [Matrix.SpecialLinearGroup.mapGL_eq_toGL]
    have h := congrFun (hf.slash_eq a (Subgroup.mem_top _)) τ
    simpa only [ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_ofNat] using h
  let D (c : psl2zToPSL2R.range.CuspOrbit) :
      {d : psl2zToPSL2R.range.CuspDatum // d.cuspOrbit = c} :=
    ⟨cuspDatumInfty, Subsingleton.elim _ _⟩
  have hm : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0 := by
    simpa only [Subgroup.strictLevel_top, Nat.cast_one, SlashAction.slash_one] using
      hf.meromorphicAt_cuspFunction_slash 1
  have hc (c : psl2zToPSL2R.range.CuspOrbit) :
      _root_.MeromorphicAt (weightTwoCuspCoeff f (D c).val) 0 := by
    apply (((_root_.MeromorphicAt.const (1 / (2 * (Real.pi : ℂ) * I)) 0).mul hm).div
      (_root_.MeromorphicAt.id 0)).congr
    exact Filter.Eventually.of_forall fun q ↦
      (weightTwoCuspCoeff_cuspDatumInfty f q).symm
  exact Subgroup.CompactifiedQuotient.exists_weightTwoDifferential hcov hf.mdifferentiable D hc

end TauCeti.IsWeakForm
