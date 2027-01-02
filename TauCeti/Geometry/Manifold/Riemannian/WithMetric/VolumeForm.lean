/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.VolumeForm

/-!
# The volume form of the copy of a manifold carrying a metric

Let `M` be an oriented manifold and `g` a Riemannian metric on `M`. The volume form of the copy
`TauCeti.WithMetric g` of `M` is the volume form of `g` on `M`, read through the differential of
`TauCeti.WithMetric.ofWithMetric` (`TauCeti.riemannianVolumeForm_withMetric_apply`). For two metrics
`g` and `g'`, the volume forms of the two copies differ by the relative volume density
(`TauCeti.riemannianVolumeForm_withMetric_mfderiv_toWithMetric`).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

open WithMetric Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ} {k k' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I k' E (fun x : M ↦ TangentSpace I x))
  (oM : Manifold.Orientation I M (Fin n))

/-- The volume form of the copy of `M` carrying `g` is the volume form of `g` on `M`, evaluated on
the corresponding tangent vectors. -/
theorem riemannianVolumeForm_withMetric_apply (x : WithMetric g) (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm (oM.withMetric g) x v =
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      riemannianVolumeForm oM x.ofWithMetric fun i ↦ mfderiv I I ofWithMetric x (v i) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [← mpullback_riemannianVolumeForm_apply_of_isOrientationPreservingAt
    (oM.isOrientationPreservingAt_ofWithMetric g x) fun v w ↦ ?_, mpullback_apply]
  rw [g.inner_eq]
  exact (inner_def x v w).symm

/-- The volume form of the copy of `M` carrying `g'` is the relative volume density times that of
the copy carrying `g`, evaluated on the vectors corresponding to the same tangent vectors of `M`. -/
theorem riemannianVolumeForm_withMetric_mfderiv_toWithMetric (x : M)
    (v : Fin n → TangentSpace I x) :
    riemannianVolumeForm (oM.withMetric g') (toWithMetric g' x)
        (fun i ↦ mfderiv I I (toWithMetric g') x (v i)) =
      relativeVolumeDensity g g' x * riemannianVolumeForm (oM.withMetric g) (toWithMetric g x)
        fun i ↦ mfderiv I I (toWithMetric g) x (v i) := by
  have hv {k₀ : ℕ∞ω} (g₀ : ContMDiffRiemannianMetric I k₀ E (fun x : M ↦ TangentSpace I x)) :
      (fun i ↦ mfderiv I I ofWithMetric (toWithMetric g₀ x)
        (mfderiv I I (toWithMetric g₀) x (v i))) = v :=
    funext fun i ↦ mfderiv_ofWithMetric_mfderiv_toWithMetric x (v i)
  rw [riemannianVolumeForm_withMetric_apply, riemannianVolumeForm_withMetric_apply, hv, hv]
  exact riemannianVolumeForm_apply_eq_relativeVolumeDensity_mul g g' oM x v

end TauCeti
