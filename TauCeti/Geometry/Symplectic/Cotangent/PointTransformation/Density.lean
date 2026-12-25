/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Form
public import TauCeti.Geometry.Manifold.VectorBundle.Density

/-!
# Vertical forms with values in the spatial density line

A chart at `a` represents a density by a real number. The transition from that
frame to the one at `b` multiplies the number by the absolute determinant of
the tangent coordinate change from `b` to `a`. This scalar depends on the spatial
point but is fixed in a vertical derivative.

The equalities below are in the density fibre of the spatial manifold. No
orientation, metric or choice of volume form is needed.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Topology
open scoped Manifold

namespace TauCeti

variable {S H M : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace H] {I : ModelWithCorners ℝ S H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a b x : M}

theorem DensityBundle.symm_trivializationAt_abs_det_mul
    (hx : x ∈ (chartAt H a).source ∩ (chartAt H b).source) (t : ℝ) :
    (trivializationAt ℝ (DensityBundle I M) b).symm x
      (|(tangentCoordChange I b a x).det| * t) =
        (trivializationAt ℝ (DensityBundle I M) a).symm x t := by
  have hm : x ∈ (trivializationAt ℝ (DensityBundle I M) a).baseSet ∩
      (trivializationAt ℝ (DensityBundle I M) b).baseSet := by
    simpa only [DensityBundle.baseSet_trivializationAt] using hx
  have hc := DFunLike.congr_fun (DensityBundle.coordChangeL_trivializationAt (I := I) hx) t
  rw [ContinuousLinearEquiv.coe_coe, Trivialization.coordChangeL_apply _ _ hm,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hc
  rw [← hc, Trivialization.symm_apply_apply_mk _ hm.2]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
  {z : E × StrongDual ℝ E}

/-- The density obtained by evaluating the momentum on a vertical variation is intrinsic. -/
theorem cotangentPointTransform_density (hx : x ∈ (chartAt H a).source ∩ (chartAt H b).source)
    (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g (f z.1))
    (hi : g ∘ f =ᶠ[𝓝 z.1] id) (v : E) :
    (trivializationAt ℝ (DensityBundle I M) b).symm x
      ((cotangentPointTransform f g |(tangentCoordChange I b a x).det| z).2
        (fderiv ℝ f z.1 v)) =
      (trivializationAt ℝ (DensityBundle I M) a).symm x (z.2 v) := by
  rw [cotangentPointTransform_snd_fderiv _ hf hg hi,
    DensityBundle.symm_trivializationAt_abs_det_mul hx]

/-- The vertical two-form gives the same density in the two field charts. -/
theorem cotangentPointTransform_symplectic_density
    (hx : x ∈ (chartAt H a).source ∩ (chartAt H b).source) (hf : DifferentiableAt ℝ f z.1)
    (hg : DifferentiableAt ℝ g (f z.1))
    (hA : DifferentiableAt ℝ (fderiv ℝ g) (f z.1)) (hi : g ∘ f =ᶠ[𝓝 z.1] id)
    (v w : E × StrongDual ℝ E) :
    let T := cotangentPointTransform f g |(tangentCoordChange I b a x).det|
    (trivializationAt ℝ (DensityBundle I M) b).symm x
      (strongDualCotangentSymplecticForm (fderiv ℝ T z v) (fderiv ℝ T z w)) =
        (trivializationAt ℝ (DensityBundle I M) a).symm x
          (strongDualCotangentSymplecticForm v w) := by
  exact (congrArg ((trivializationAt ℝ (DensityBundle I M) b).symm x)
    (strongDualCotangentSymplecticForm_fderiv_cotangentPointTransform
      |(tangentCoordChange I b a x).det| hf hg hA hi v w)).trans
        (DensityBundle.symm_trivializationAt_abs_det_mul hx _)

end TauCeti
