/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.WeightTwoDifferential
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# The normalized differential residue at the modular cusp

The actual native cusp coefficient identifies the residue at infinity with the Laurent
constant coefficient divided by 2πi. Cusp meromorphy permits poles; analyticity at zero is
not assumed. A one-form holomorphic in the interior has zero residue at the unique cusp.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm Set Topology
  UpperHalfPlane
open NormedSpace _root_.MulAction TauCeti.RiemannSurface
open _root_.Subgroup.CompactifiedQuotient TauCeti.ModularGroup
open scoped Manifold MatrixGroups

namespace TauCeti.ModularGroup

/-- At the canonical modular cusp, the weight-two coefficient is the normalized cusp function
 divided by its coordinate. At zero both sides use the zero value of division. -/
@[simp]
theorem weightTwoCuspCoeff_cuspDatumInfty (H : ℍ → ℂ) (q : ℂ) :
    weightTwoCuspCoeff H cuspDatumInfty q =
      (1 / (2 * (Real.pi : ℂ) * I)) * UpperHalfPlane.cuspFunction 1 H q / q := by
  by_cases hq : q = 0
  · subst q
    simp [weightTwoCuspCoeff_def]
  · simp [weightTwoCuspCoeff_def, cuspDatumInfty_width, cuspDatumInfty_scaling,
      smulDeriv_one, UpperHalfPlane.cuspFunction_of_ne_zero, hq]

/-- A one-form on the compactified full modular-group quotient that is holomorphic in the
interior has zero residue at its unique cusp. -/
theorem residue_infty_eq_zero
    (ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient)
    (hhol : ∀ q : orbitRel.Quotient psl2zToPSL2R.range ℍ, ω.HolomorphicAt (ofQuotient q)) :
    ω.residue (ofCusp cuspOrbitInfty) = 0 := by
  have hres := OneForm.sum_residue_eq_zero_of_forall_notMem (ω := ω)
    {ofCusp cuspOrbitInfty} (by
      intro x hx
      cases x with
      | ofQuotient q => exact hhol q
      | ofCusp c =>
        exact (hx (Finset.mem_singleton.mpr (congrArg ofCusp (Subsingleton.elim c _)))).elim)
  simpa only [Finset.sum_singleton] using hres

/-- The residue of an actual differential with the native weight-two cusp coefficient is
its scalar Laurent constant coefficient divided by 2πi. -/
theorem residue_infty_eq_two_pi_I_inv_mul_laurentQExpansion_coeff_zero
    (H : ℍ → ℂ) (ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient)
    (hmero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction 1 H) 0)
    (hcoeff : ω.coeff (cuspChart cuspDatumInfty le_rfl) =ᶠ[𝓝[≠] 0]
      weightTwoCuspCoeff H cuspDatumInfty) :
    ω.residue (ofCusp cuspOrbitInfty) =
      (1 / (2 * (Real.pi : ℂ) * I)) * (UpperHalfPlane.laurentQExpansion 1 H).coeff 0 := by
  have hchart := OneForm.residue_eq_of_mem_maximalAtlas (ω := ω)
    (IsManifold.subset_maximalAtlas (cuspChart_mem_atlas cuspDatumInfty le_rfl))
    (ofCusp_mem_cuspChart_source cuspDatumInfty le_rfl)
  rw [cuspChart_ofCusp] at hchart
  have hchart' : ω.residue (ofCusp cuspOrbitInfty) =
      Contour.residue (ω.coeff (cuspChart cuspDatumInfty le_rfl)) 0 := by
    simpa only [cuspDatumInfty_cuspOrbit] using hchart
  have hnorm : weightTwoCuspCoeff H cuspDatumInfty =ᶠ[𝓝[≠] 0]
      (fun q ↦ (1 / (2 * (Real.pi : ℂ) * I)) * (UpperHalfPlane.cuspFunction 1 H q / q)) := by
    exact Filter.Eventually.of_forall fun q ↦ by
      rw [weightTwoCuspCoeff_cuspDatumInfty, mul_div_assoc]
  rw [hchart', Contour.residue_congr_nhdsNE hcoeff,
    Contour.residue_congr_nhdsNE hnorm, Contour.residue_const_mul,
    TauCeti.UpperHalfPlane.residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero 1
      (by norm_num) H hmero]

end TauCeti.ModularGroup
