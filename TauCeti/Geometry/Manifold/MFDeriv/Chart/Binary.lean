/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Analysis.Calculus.ContDiff.MinSmoothness
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Strict derivatives of binary maps in preferred charts

At an interior point of a product, the partial derivatives of a map that is `C¹` (over `ℝ` or `ℂ`)
or analytic (over other fields) determine its strict derivative in coordinates.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F V : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'} {K : ModelWithCorners 𝕜 V H''}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]

/-- At an interior point, a map on a product of smoothness at least `minSmoothness 𝕜 1` (so `C¹`
over `ℝ` or `ℂ`, and analytic otherwise) has strict derivative `L` in preferred charts if its two
slices have derivatives given by the restrictions of `L` to the axes. -/
theorem ContMDiffAt.hasStrictFDerivAt_extChartAt_of_slices
    {n : ℕ∞ω} {m : M × N → P} {x : M} {y : N} {z : P}
    (hm : ContMDiffAt (I.prod J) K n m (x, y)) (hn : minSmoothness 𝕜 1 ≤ n) (hz : m (x, y) = z)
    (hx : I.IsInteriorPoint x) (hy : J.IsInteriorPoint y)
    (L : E × F →L[𝕜] V)
    (hl : HasFDerivAt (fun a ↦ extChartAt K z (m ((extChartAt I x).symm a, y)))
      (L.comp (ContinuousLinearMap.inl 𝕜 E F)) (extChartAt I x x))
    (hr : HasFDerivAt (fun b ↦ extChartAt K z (m (x, (extChartAt J y).symm b)))
      (L.comp (ContinuousLinearMap.inr 𝕜 E F)) (extChartAt J y y)) :
    HasStrictFDerivAt (fun w : E × F ↦ extChartAt K z
      (m ((extChartAt I x).symm w.1, (extChartAt J y).symm w.2))) L
      (extChartAt I x x, extChartAt J y y) := by
  have hxy : (x, y) ∈ (I.prod J).interior (M × N) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, hy⟩
  have hc := (contMDiffAt_iff.mp hm).2.contDiffAt
    (range_mem_nhds_isInteriorPoint (I := I.prod J) (x := (x, y)) hxy)
  simp only [hz, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe,
    Function.comp_def] at hc
  have h := hc.hasStrictFDerivAt_fderiv_of_minSmoothness_le hn
  apply h.congr_fderiv
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
    h.hasFDerivAt.differentiableAt]
  simp only [extChartAt_to_inv, hl.fderiv, hr.fderiv]
  exact L.comp_inl_add_comp_inr w
