/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.WeightTwoDifferential
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# The normalized differential residue at the modular cusp

The actual native cusp coefficient identifies the residue at infinity with the Laurent
constant coefficient divided by 2πi. Cusp meromorphy permits poles; analyticity at zero is
not assumed. This is a characteristic formula, not a scalar vanishing theorem.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm Set Topology
  UpperHalfPlane
open NormedSpace _root_.MulAction TauCeti.RiemannSurface
open _root_.Subgroup.CompactifiedQuotient TauCeti.ModularGroup
open scoped Manifold MatrixGroups

namespace TauCeti.ModularGroup

/-- The residue of an actual differential with the native weight-two cusp coefficient is
its scalar Laurent constant coefficient divided by 2πi. -/
theorem residue_infty_eq_laurentQExpansion_coeff_zero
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
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq₀ : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    simp [weightTwoCuspCoeff_def, cuspDatumInfty_width, cuspDatumInfty_scaling,
      smulDeriv_one, UpperHalfPlane.cuspFunction_of_ne_zero, hq₀]
    ring
  rw [hchart', Contour.residue_congr_nhdsNE hcoeff,
    Contour.residue_congr_nhdsNE hnorm, Contour.residue_const_mul,
    TauCeti.UpperHalfPlane.residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero 1
      (by norm_num) H hmero]

end TauCeti.ModularGroup
