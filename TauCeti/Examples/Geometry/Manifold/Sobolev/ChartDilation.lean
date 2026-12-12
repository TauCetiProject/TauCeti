/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# Example: the weak differential read in the chart `x ↦ 2x`

The chart expression of a weak differential (`TauCeti.chartWeakMFDeriv`) carries the derivative
of the inverse chart. On the real line, `u(x) = x` has the weak differential `du = id`
(`ContMDiff.hasWeakMFDerivFun_mfderiv`). Read in the chart `φ(x) = 2x` of the `C¹` maximal atlas
(`TauCeti.ChartDilationCheck.dilationChart_mem_maximalAtlas`), `u` becomes `y ↦ y / 2`, and the
chart expression `du ∘ dφ⁻¹_y` is `1/2`
(`TauCeti.ChartDilationCheck.chartWeakMFDeriv_dilationChart_mfderiv_id`), which is the weak
derivative of `y ↦ y / 2` (`TauCeti.ChartDilationCheck.hasWeakFDerivOn_half`, obtained from
`TauCeti.HasWeakMFDerivFun.hasWeakFDerivOn_extend`). Without the factor `dφ⁻¹_y`, the value `1`
of `du` in the identity chart would have to be a weak derivative of `y ↦ y / 2`, and it is not
(`TauCeti.ChartDilationCheck.not_hasWeakFDerivOn_half_one`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti.ChartDilationCheck

/-- The chart `x ↦ 2x` of the real line. -/
def dilationChart : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph

theorem coe_dilationChart : ⇑dilationChart = fun x ↦ 2 * x := by
  ext x
  simp [dilationChart]

theorem coe_dilationChart_symm : ⇑dilationChart.symm = fun x ↦ 2⁻¹ * x := by
  ext x
  simp [dilationChart]

/-- The chart `x ↦ 2x` belongs to the `C¹` maximal atlas of the real line. -/
theorem dilationChart_mem_maximalAtlas : dilationChart ∈ IsManifold.maximalAtlas 𝓘(ℝ) 1 ℝ := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, coe_dilationChart, coe_dilationChart_symm]
  exact ⟨(contDiff_const.mul contDiff_id).contMDiff.contMDiffOn,
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn⟩

/-- In the chart `x ↦ 2x`, the inverse chart is `y ↦ y / 2`. -/
theorem coe_dilationChart_extend_symm :
    ⇑(dilationChart.extend 𝓘(ℝ)).symm = fun y ↦ 2⁻¹ * y := by
  rw [OpenPartialHomeomorph.extend_coe_symm, coe_dilationChart_symm, modelWithCornersSelf_coe_symm,
    Function.comp_id]

/-- The chart `x ↦ 2x` has the whole line as its target. -/
theorem dilationChart_extend_target : (dilationChart.extend 𝓘(ℝ)).target = univ := by
  simp [dilationChart]

/-- The chart expression of the weak differential `du = id` of `u(x) = x` in the chart `x ↦ 2x`
is `1/2` at every point. -/
theorem chartWeakMFDeriv_dilationChart_mfderiv_id (y : ℝ) :
    chartWeakMFDeriv 𝓘(ℝ) dilationChart (fun x ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) x) y =
      (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  -- `dilationChart` is the chart `Homeomorph.mulLeft₀ (algebraMap ℝ ℝ 2)` of
  -- `chartTangentHom_mulLeft₀` up to `algebraMap ℝ ℝ 2 = 2`, which holds by definition.
  refine ((chartWeakMFDeriv_eq_chartTangentHom id dilationChart y).trans
    (chartTangentHom_mulLeft₀ (OpenPartialHomeomorph.refl ℝ) id _ (c := (2 : ℝ)) two_ne_zero
      y)).trans ?_
  rw [chartTangentHom_refl, mfderiv_id]
  ext
  simp

/-- **The `φ(x) = 2x` Check.** Read in the chart `x ↦ 2x`, the weak differential `id` of `u(x) = x`
gives the weak derivative `1/2` of the representative `y ↦ y / 2`. -/
theorem hasWeakFDerivOn_half :
    HasWeakFDerivOn volume ⊤ (fun y : ℝ ↦ 2⁻¹ * y)
      (fun _ ↦ (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  have h := (contMDiff_id (I := 𝓘(ℝ)) (n := 1)).hasWeakMFDerivFun_mfderiv.hasWeakFDerivOn_extend
    dilationChart_mem_maximalAtlas
  have hΩ : (⟨(dilationChart.extend 𝓘(ℝ)).target, dilationChart.isOpen_extend_target⟩ :
      TopologicalSpace.Opens ℝ) = ⊤ :=
    TopologicalSpace.Opens.ext (by
      simp only [TopologicalSpace.Opens.coe_mk, dilationChart_extend_target,
        TopologicalSpace.Opens.coe_top])
  rw [hΩ, coe_dilationChart_extend_symm] at h
  exact h.congr_ae_deriv (.of_forall chartWeakMFDeriv_dilationChart_mfderiv_id)

/-- Without the factor `dφ⁻¹_y`, the value `1` of the weak differential `du = id` of `u(x) = x`
would have to be a weak derivative of the representative `y ↦ y / 2` in the chart `x ↦ 2x`, and it
is not. -/
theorem not_hasWeakFDerivOn_half_one :
    ¬ HasWeakFDerivOn volume ⊤ (fun y : ℝ ↦ 2⁻¹ * y) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have hae := h.ae_eq hasWeakFDerivOn_half
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hae
  obtain ⟨y, hy⟩ := hae.exists
  have h1 := congrArg (· 1) hy
  norm_num at h1

end TauCeti.ChartDilationCheck
