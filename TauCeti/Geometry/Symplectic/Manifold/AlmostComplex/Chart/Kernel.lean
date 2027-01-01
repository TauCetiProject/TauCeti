/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Invariant kernels of derivatives, read in a chart

Let `J` be a smooth almost complex structure on a manifold `M` without boundary, let `φ` be the
extended chart at `x`, let `f : M → F` be a map into a normed space, and let `z` be a point of the
chart target. If the kernel of the differential of `f` at `φ⁻¹ z` is stable under `J`, then the
kernel of the derivative of `f ∘ φ⁻¹` at `z` is stable
under the structure `J.inChart x z` read in the chart
(`TauCeti.SmoothAlmostComplexStructure.fderiv_comp_extChartAt_symm_inChart_apply_eq_zero`). This is
how the statement that the tangent planes of a level set are complex passes to coordinates.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) (x : M)

/-- **An invariant kernel, read in a chart.** Let `z` be a point of the target of the extended chart
`φ` at `x`. If the kernel of the differential of `f` at `φ⁻¹ z` is stable under `J`, then the kernel
of the derivative of `f ∘ φ⁻¹` at `z` is stable under `J.inChart x z`. Where `f ∘ φ⁻¹` is not
differentiable its derivative is zero, and there is nothing to prove. -/
theorem fderiv_comp_extChartAt_symm_inChart_apply_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {z : E} (hz : z ∈ (extChartAt I x).target)
    (h : ∀ w, mvfderiv I f ((extChartAt I x).symm z) w = 0 →
      mvfderiv I f ((extChartAt I x).symm z) (J ((extChartAt I x).symm z) w) = 0)
    {v : E} (hv : fderiv ℝ (f ∘ (extChartAt I x).symm) z v = 0) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) z (J.inChart x z v) = 0 := by
  by_cases hd : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) z
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl -- the zero map vanishes on every vector
  rw [J.fderiv_comp_extChartAt_symm_inChart_apply x hz hd]
  refine h _ ?_
  -- The same formula at `J v` gives `d(f ∘ φ⁻¹) (J (J v)) = df (J (J (dφ⁻¹ v)))`, and `J² = -1`.
  have h := J.fderiv_comp_extChartAt_symm_inChart_apply x hz hd (J.inChart x z v)
  simp only [J.inChart_inChart x hz, J.mfderiv_extChartAt_symm_inChart_apply x hz, J.apply_apply,
    I.range_eq_univ, mfderivWithin_univ, map_neg] at h ⊢
  exact (neg_inj.1 h).symm.trans hv

end SmoothAlmostComplexStructure

end TauCeti
