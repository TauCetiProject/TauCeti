/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Curve.OrientedNormal
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Continuity of the signed geodesic curvature

On an oriented Riemannian surface, the signed geodesic curvature of a curve `γ` relative to its
oriented unit normal is the oriented area of its velocity and its covariant acceleration divided by
the cube of its speed:

`k_g = vol(γ', D_t γ') / ‖γ'‖³`.

Both the Riemannian volume form and the lifts of `γ'` and `D_t γ'` to the tangent bundle are
continuous for a `C²` curve, so a regular `C²` curve has continuous signed geodesic curvature. In
particular `k_g` is integrable on every compact interval, as the Gauss–Bonnet formula for a domain
with a `C²` regular boundary requires.

## Main results

* `TauCeti.Manifold.geodesicCurvature_orientedUnitNormal_eq_riemannianVolumeForm`:
  the volume-form identity for signed geodesic curvature.
* `TauCeti.Manifold.continuousAt_geodesicCurvature_orientedUnitNormal`:
  continuity at every parameter where the curve is `C²` with nonzero velocity.
* `TauCeti.Manifold.continuousOn_geodesicCurvature_orientedUnitNormal` and
  `TauCeti.Manifold.continuous_geodesicCurvature_orientedUnitNormal`:
  continuity on an open set and on all of `ℝ`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 9.
-/

public section

open Bundle CovariantDerivative Filter TauCeti TauCeti.Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

/-- The signed geodesic curvature relative to the oriented unit normal is the oriented area of the
velocity and the covariant acceleration, divided by the cube of the speed. -/
theorem geodesicCurvature_orientedUnitNormal_eq_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin 2)) (γ : ℝ → M) (t : ℝ) :
    geodesicCurvature (I := I) γ (orientedUnitNormal o γ) t =
      riemannianVolumeForm o (γ t) ![curveVelocity I γ t,
        acceleration (leviCivitaConnection I M) γ t] / ‖curveVelocity I γ t‖ ^ 3 := by
  let := o.fact_finrank_tangentSpace (γ t)
  have hi : inner ℝ (acceleration (leviCivitaConnection I M) γ t)
      ((o.orientationAt (γ t)).rightAngleRotation (curveVelocity I γ t)) =
      (o.orientationAt (γ t)).areaForm (curveVelocity I γ t)
        (acceleration (leviCivitaConnection I M) γ t) := by
    rw [real_inner_comm]
    exact (o.orientationAt (γ t)).inner_rightAngleRotation_left _ _
  rw [geodesicCurvature_def, orientedUnitNormal_apply, NormedSpace.normalize, map_smul,
    real_inner_smul_right, hi, o.riemannianVolumeForm_eq_areaForm]
  ring

/-- The signed geodesic curvature of a curve relative to its oriented unit normal is continuous at
every parameter where the curve is `C²` with nonzero velocity. -/
theorem continuousAt_geodesicCurvature_orientedUnitNormal
    (o : Manifold.Orientation I M (Fin 2)) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (hne : curveVelocity I γ t ≠ 0) :
    ContinuousAt (geodesicCurvature (I := I) γ (orientedUnitNormal o γ)) t := by
  let cov := leviCivitaConnection I M
  have hV : ContMDiffAt 𝓘(ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) t := by
    rw [← funext (curveVelocityLift_apply (I := I) γ)]
    exact hγ.contMDiffAt_curveVelocityLift (by norm_num)
  have hA : ContMDiffAt 𝓘(ℝ) I.tangent 0
      (fun t ↦ TotalSpace.mk' E (γ t) (acceleration cov γ t)) t :=
    contMDiffAt_acceleration_leviCivitaConnection (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (by simpa using hγ)
  have harea : ContinuousAt (fun t ↦ riemannianVolumeForm o (γ t)
      ![curveVelocity I γ t, acceleration cov γ t]) t := by
    let : IsManifold I (0 + 1) M := by
      simpa using (inferInstance : IsManifold I 1 M)
    let : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
      simpa using (inferInstance : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I)
    exact (isSmoothForm_riemannianVolumeForm (n := 0) o).tendsto_apply
      (v := fun r ↦ ![curveVelocity I γ r, acceleration cov γ r])
      (v₀ := ![curveVelocity I γ t, acceleration cov γ t]) hγ.continuousAt.tendsto fun i ↦ by
        fin_cases i
        · exact hV.continuousAt.tendsto
        · exact hA.continuousAt.tendsto
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have hnorm := (hγ.of_le (m := 1) (by norm_num)).continuousAt_norm_curveVelocity
  exact (harea.div (hnorm.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).congr
    (Eventually.of_forall fun t ↦
      (geodesicCurvature_orientedUnitNormal_eq_riemannianVolumeForm o γ t).symm)

/-- The signed geodesic curvature of a curve relative to its oriented unit normal is continuous on
an open set of parameters on which the curve is `C²` with nonzero velocity. -/
theorem continuousOn_geodesicCurvature_orientedUnitNormal
    (o : Manifold.Orientation I M (Fin 2)) {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ s) (hne : ∀ t ∈ s, curveVelocity I γ t ≠ 0) :
    ContinuousOn (geodesicCurvature (I := I) γ (orientedUnitNormal o γ)) s := fun t ht ↦
  (continuousAt_geodesicCurvature_orientedUnitNormal o (hγ.contMDiffAt (hs.mem_nhds ht))
    (hne t ht)).continuousWithinAt

/-- A regular `C²` curve on an oriented surface has continuous signed geodesic curvature relative
to its oriented unit normal. -/
theorem continuous_geodesicCurvature_orientedUnitNormal
    (o : Manifold.Orientation I M (Fin 2)) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 2 γ) (hne : ∀ t, curveVelocity I γ t ≠ 0) :
    Continuous (geodesicCurvature (I := I) γ (orientedUnitNormal o γ)) :=
  continuous_iff_continuousAt.2 fun t ↦
    continuousAt_geodesicCurvature_orientedUnitNormal o (hγ t) (hne t)

end TauCeti.Manifold
