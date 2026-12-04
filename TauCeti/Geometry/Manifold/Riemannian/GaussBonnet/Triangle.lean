/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Integral
import TauCeti.Analysis.InnerProductSpace.ComplexPairCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.GaussBonnet.CurvatureIntegral
public import TauCeti.Geometry.Manifold.Riemannian.Surface.Frame.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Triangle
import TauCeti.Analysis.Complex.TriangleTurning
import TauCeti.Analysis.Contour.Winding.RealIntegral.Argument
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Gauss–Bonnet on a coordinate triangle

On a positively oriented surface parametrization, the image of the triangle with
vertices `0`, `1`, and `Complex.I` has total Gaussian curvature plus oriented
boundary geodesic curvature and exterior corner angles equal to `2π`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Complex CovariantDerivative InnerProductGeometry MeasureTheory Set
open TauCeti TauCeti.Manifold
open scoped ComplexConjugate ContDiff Interval Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (e : PartialDiffeomorph 𝓘(ℝ, ℂ) J ℂ M ∞)

private theorem segment_subset_standardTriangle {a b : ℂ}
    (ha : a ∈ ({0, 1, Complex.I} : Set ℂ)) (hb : b ∈ ({0, 1, Complex.I} : Set ℂ)) :
    segment ℝ a b ⊆ convexHull ℝ ({0, 1, Complex.I} : Set ℂ) :=
  (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)

private theorem lineMap_mem_source_of_triangle {a b : ℂ}
    (htriangle : convexHull ℝ ({0, 1, Complex.I} : Set ℂ) ⊆ e.source)
    (ha : a ∈ ({0, 1, Complex.I} : Set ℂ)) (hb : b ∈ ({0, 1, Complex.I} : Set ℂ))
    {t : ℝ} (ht : t ∈ Icc 0 1) : AffineMap.lineMap a b t ∈ e.source :=
  htriangle (segment_subset_standardTriangle ha hb (lineMap_mem_segment ℝ a b ht))

variable [IsManifold J ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace J : M → Type _)]

section Curvature

variable [T2Space M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle J ∞ E (TangentSpace J : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace J : M → Type _)]

/-- The oriented integral of the aligned frame's connection form on the boundary of
a coordinate triangle is minus its total Gaussian curvature. -/
theorem pathIntegral_connectionForm_triangle
    (o : TauCeti.Manifold.Orientation J M (Fin 2))
    (htriangle : convexHull ℝ ({0, 1, Complex.I} : Set ℂ) ⊆ e.source)
    (harea : ∀ z ∈ convexHull ℝ ({0, 1, Complex.I} : Set ℂ),
      0 ≤ riemannianVolumeForm o (e z)
        (fun i ↦ mfderiv 𝓘(ℝ, ℂ) J e z (Complex.basisOneI i))) :
    pathIntegral ((e.isLocalFrameOn_alignedOrthonormalFrame o).connectionForm
        (leviCivitaConnection J M) 0 1) (e ∘ AffineMap.lineMap 0 1) 0 1 +
      pathIntegral ((e.isLocalFrameOn_alignedOrthonormalFrame o).connectionForm
        (leviCivitaConnection J M) 0 1) (e ∘ AffineMap.lineMap 1 Complex.I) 0 1 -
      pathIntegral ((e.isLocalFrameOn_alignedOrthonormalFrame o).connectionForm
        (leviCivitaConnection J M) 0 1) (e ∘ AffineMap.lineMap 0 Complex.I) 0 1 =
      -(∫ x in e '' convexHull ℝ ({0, 1, Complex.I} : Set ℂ),
        (leviCivitaConnection J M).scalarCurvature x / 2 ∂riemannianVolume J M) := by
  let hs := e.isLocalFrameOn_alignedOrthonormalFrame o
  let α := hs.connectionForm (leviCivitaConnection J M) 0 1
  let β := mpullback 𝓘(ℝ, ℂ) J e α
  let T := convexHull ℝ ({0, 1, Complex.I} : Set ℂ)
  have hseg {a b : ℂ} (ha : a ∈ ({0, 1, Complex.I} : Set ℂ))
      (hb : b ∈ ({0, 1, Complex.I} : Set ℂ)) :
      pathIntegral β (AffineMap.lineMap a b) 0 1 =
        pathIntegral α (e ∘ AffineMap.lineMap a b) 0 1 := by
    apply pathIntegral_mpullback
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hz := e.lineMap_mem_source_of_triangle htriangle ha hb ht
      exact (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    · intro t _
      exact AffineMap.hasDerivAt_lineMap.differentiableAt.mdifferentiableAt
  have hdet : 0 < TauCeti.Green.triangleDet 0 1 Complex.I := by
    norm_num [TauCeti.Green.triangleDet_def]
  have hregular := hs.contDiffOn_mpullback_connectionForm
    (cov := leviCivitaConnection J M) (by simp) e.open_target
    e.open_source (e.contMDiffOn.of_le (by simp)) (fun _ hz ↦ e.map_source hz)
  have hStokes := TauCeti.Green.pathIntegral_boundary_triangle hdet e.open_source htriangle hregular
  have hcompact : IsCompact T :=
    (((Set.finite_singleton Complex.I).insert 1).insert 0).isCompact_convexHull ℝ
  have harea' := hs.setIntegral_extDeriv_mpullback_connectionForm o e.open_target
    (fun _ hx ↦ e.orthonormal_alignedOrthonormalFrame o hx)
    (fun _ hx ↦ e.riemannianVolumeForm_alignedOrthonormalFrame o hx)
    (isMetricCompatible_leviCivitaConnection (I := J) (M := M))
    Complex.basisOneI hcompact.isClosed.measurableSet
    (e.injOn.mono htriangle)
    (fun z hz ↦ (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (htriangle hz))).of_le (by simp))
    (fun _ hz ↦ e.map_source (htriangle hz)) harea
  -- In the Stokes identity, the pulled-back one-form is the local definition `β`.
  have hStokes' : pathIntegral β (AffineMap.lineMap 0 1) 0 1 +
      pathIntegral β (AffineMap.lineMap 1 Complex.I) 0 1 -
      pathIntegral β (AffineMap.lineMap 0 Complex.I) 0 1 =
      ∫ z in T, extDeriv β z ![1, Complex.I] := hStokes
  rw [hseg (by simp) (by simp), hseg (by simp) (by simp), hseg (by simp) (by simp)] at hStokes'
  exact hStokes'.trans (by
    simpa only [Complex.coe_basisOneI, Complex.addHaar_basisOneI] using harea')

end Curvature

variable (o : TauCeti.Manifold.Orientation J M (Fin 2))

private theorem frameVelocityCoordinates_lineMap {a b : ℂ} {t : ℝ}
    (ht : AffineMap.lineMap a b t ∈ e.source) :
    frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap a b) t =
      innerPairCoordinates (fun i ↦ e.alignedOrthonormalFrame o i (e (AffineMap.lineMap a b t)))
        (e.coordinateVectorField (b - a) (e (AffineMap.lineMap a b t))) := by
  rw [frameVelocityCoordinates_def, e.curveVelocity_comp_lineMap (by simp) ht, Function.comp_apply]

private theorem frameVelocityCoordinates_lineMap_zero {a b : ℂ} (ha : a ∈ e.source) :
    frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap a b) 0 =
      innerPairCoordinates (fun i ↦ e.alignedOrthonormalFrame o i (e a))
        (e.coordinateVectorField (b - a) (e a)) := by
  rw [e.frameVelocityCoordinates_lineMap o (by rwa [AffineMap.lineMap_apply_zero]),
    AffineMap.lineMap_apply_zero]

private theorem frameVelocityCoordinates_lineMap_one {a b : ℂ} (hb : b ∈ e.source) :
    frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap a b) 1 =
      innerPairCoordinates (fun i ↦ e.alignedOrthonormalFrame o i (e b))
        (e.coordinateVectorField (b - a) (e b)) := by
  rw [e.frameVelocityCoordinates_lineMap o (by rwa [AffineMap.lineMap_apply_one]),
    AffineMap.lineMap_apply_one]

local notation "edgeVelocity[" a ", " b "]" =>
  frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap a b)

private theorem frameVelocityCoordinates_lineMap_I_one_sub (hI : Complex.I ∈ e.source) :
    edgeVelocity[1, Complex.I] 1 =
      edgeVelocity[0, Complex.I] 1 -
        (‖e.coordinateVectorField 1 (e Complex.I)‖ : ℂ) := by
  rw [e.frameVelocityCoordinates_lineMap_one o hI, e.frameVelocityCoordinates_lineMap_one o hI,
    sub_zero, e.coordinateVectorField_sub, innerPairCoordinates_sub,
    e.innerPairCoordinates_alignedOrthonormalFrame_coordinateVectorField_one o (e.map_source hI)]

private theorem frameVelocityCoordinates_lineMap_im_pos {a : ℂ} (ha : a = 0 ∨ a = 1) {t : ℝ}
    (ht : AffineMap.lineMap a Complex.I t ∈ e.source)
    (hpres : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o e (AffineMap.lineMap a Complex.I t)) :
    0 < (frameVelocityCoordinates (e.alignedOrthonormalFrame o)
      (e ∘ AffineMap.lineMap a Complex.I) t).im := by
  have hY := e.inner_alignedOrthonormalFrame_one_coordinateVectorField_I_pos o (e.map_source ht)
    ((e.left_inv ht).symm ▸ hpres)
  rw [e.frameVelocityCoordinates_lineMap o ht, innerPairCoordinates_im]
  rcases ha with rfl | rfl
  · simpa only [sub_zero] using hY
  · rw [e.coordinateVectorField_sub, inner_sub_right,
      (e.inner_alignedOrthonormalFrame_coordinateVectorField_one o (e.map_source ht)).2.2,
      sub_zero]
    exact hY

variable [IsContMDiffRiemannianBundle J ∞ E (TangentSpace J : M → Type _)]

private theorem contDiffAt_frameVelocityCoordinates_lineMap {a b : ℂ} {t : ℝ}
    (ht : AffineMap.lineMap a b t ∈ e.source) :
    ContDiffAt ℝ 1 (frameVelocityCoordinates (e.alignedOrthonormalFrame o)
      (e ∘ AffineMap.lineMap a b)) t := by
  have hs := e.isLocalFrameOn_alignedOrthonormalFrame o
  have hγ := e.contMDiffAt_comp_lineMap ht
  exact contDiffAt_frameVelocityCoordinates
    (fun i ↦ ((hs.contMDiffAt e.open_target (e.map_source ht) i).of_le (by simp)).comp t
      (hγ.of_le (by simp)))
    (hγ.of_le (by simp))

private theorem integral_im_div_frameVelocityCoordinates_lineMap_zero_one
    (htriangle : convexHull ℝ ({0, 1, Complex.I} : Set ℂ) ⊆ e.source) :
    (∫ t in (0 : ℝ)..1, (deriv edgeVelocity[0, 1] t / edgeVelocity[0, 1] t).im) = 0 := by
  have hm (t : ℝ) (ht : t ∈ uIcc 0 1) : AffineMap.lineMap (0 : ℂ) 1 t ∈ e.source :=
    e.lineMap_mem_source_of_triangle htriangle (by simp) (by simp)
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hX (t : ℝ) (ht : t ∈ uIcc 0 1) :
      frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap 0 1) t =
        (‖e.coordinateVectorField 1 (e (AffineMap.lineMap 0 1 t))‖ : ℂ) := by
    rw [e.frameVelocityCoordinates_lineMap o (hm t ht), sub_zero,
      e.innerPairCoordinates_alignedOrthonormalFrame_coordinateVectorField_one o
        (e.map_source (hm t ht))]
  apply Complex.integral_im_div_eq_zero_of_pos_real
  · exact fun t ht ↦
      (e.contDiffAt_frameVelocityCoordinates_lineMap o (hm t ht)).contDiffWithinAt
  · intro t ht
    rw [hX t ht, ofReal_im]
  · intro t ht
    rw [hX t ht, ofReal_re]
    exact (e.inner_alignedOrthonormalFrame_coordinateVectorField_one o
      (e.map_source (hm t ht))).2.1

private theorem angle_innerPairCoordinates_aligned {x : M} (hx : x ∈ e.target)
    (v w : TangentSpace J x) :
    angle (innerPairCoordinates (e.alignedOrthonormalFrame o · x) v)
      (innerPairCoordinates (e.alignedOrthonormalFrame o · x) w) = angle v w :=
  angle_innerPairCoordinates (e.orthonormal_alignedOrthonormalFrame o hx)
    ((e.isLocalFrameOn_alignedOrthonormalFrame o).generating hx) v w

private theorem angle_frameVelocityCoordinates_corner_one (h₁ : (1 : ℂ) ∈ e.source) :
    angle (-(‖e.coordinateVectorField 1 (e 1)‖ : ℂ))
      (frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap 1 Complex.I)
        0) =
      angle (-e.coordinateVectorField 1 (e 1)) (e.coordinateVectorField (Complex.I - 1) (e 1)) := by
  rw [e.frameVelocityCoordinates_lineMap_zero o h₁,
    ← e.innerPairCoordinates_alignedOrthonormalFrame_coordinateVectorField_one o (e.map_source h₁),
    ← innerPairCoordinates_neg]
  exact e.angle_innerPairCoordinates_aligned o (e.map_source h₁) _ _

private theorem angle_frameVelocityCoordinates_corner_I (hI : Complex.I ∈ e.source) :
    angle
      (-frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap 1 Complex.I)
        1)
      (-frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap 0 Complex.I)
        1) =
      angle (-e.coordinateVectorField (Complex.I - 1) (e Complex.I))
        (-e.coordinateVectorField Complex.I (e Complex.I)) := by
  rw [e.frameVelocityCoordinates_lineMap_one o hI, e.frameVelocityCoordinates_lineMap_one o hI,
    sub_zero, ← innerPairCoordinates_neg, ← innerPairCoordinates_neg]
  exact e.angle_innerPairCoordinates_aligned o (e.map_source hI) _ _

private theorem angle_frameVelocityCoordinates_corner_zero (h₀ : (0 : ℂ) ∈ e.source) :
    angle
      (frameVelocityCoordinates (e.alignedOrthonormalFrame o) (e ∘ AffineMap.lineMap 0 Complex.I)
        0)
      (‖e.coordinateVectorField 1 (e 0)‖ : ℂ) =
      angle (e.coordinateVectorField Complex.I (e 0)) (e.coordinateVectorField 1 (e 0)) := by
  rw [e.frameVelocityCoordinates_lineMap_zero o h₀, sub_zero,
    ← e.innerPairCoordinates_alignedOrthonormalFrame_coordinateVectorField_one o (e.map_source h₀)]
  exact e.angle_innerPairCoordinates_aligned o (e.map_source h₀) _ _

private theorem triangle_turning
    (htriangle : convexHull ℝ ({0, 1, Complex.I} : Set ℂ) ⊆ e.source)
    (hpres : ∀ z ∈ convexHull ℝ ({0, 1, Complex.I} : Set ℂ),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o e z) :
    (∫ t in (0 : ℝ)..1, (deriv edgeVelocity[0, 1] t / edgeVelocity[0, 1] t).im) +
      (∫ t in (0 : ℝ)..1, (deriv edgeVelocity[1, Complex.I] t /
        edgeVelocity[1, Complex.I] t).im) -
      (∫ t in (0 : ℝ)..1, (deriv edgeVelocity[0, Complex.I] t /
        edgeVelocity[0, Complex.I] t).im) +
      (Real.pi - angle (-e.coordinateVectorField 1 (e 1))
        (e.coordinateVectorField (Complex.I - 1) (e 1))) +
      (Real.pi - angle (-e.coordinateVectorField (Complex.I - 1) (e Complex.I))
        (-e.coordinateVectorField Complex.I (e Complex.I))) +
      (Real.pi - angle (e.coordinateVectorField Complex.I (e 0))
        (e.coordinateVectorField 1 (e 0))) = 2 * Real.pi := by
  have hsmooth {a b : ℂ} (ha : a ∈ ({0, 1, Complex.I} : Set ℂ))
      (hb : b ∈ ({0, 1, Complex.I} : Set ℂ)) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ContDiffAt ℝ 1 edgeVelocity[a, b] t :=
    e.contDiffAt_frameVelocityCoordinates_lineMap o (e.lineMap_mem_source_of_triangle htriangle
      ha hb ht)
  have hi {a : ℂ} (ha : a = 0 ∨ a = 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      0 < (edgeVelocity[a, Complex.I] t).im := by
    have ha' : a ∈ ({0, 1, Complex.I} : Set ℂ) := by
      rcases ha with rfl | rfl <;> simp
    exact e.frameVelocityCoordinates_lineMap_im_pos o ha
      (e.lineMap_mem_source_of_triangle htriangle ha' (by simp) ht)
      (hpres _ (segment_subset_standardTriangle ha' (by simp) (lineMap_mem_segment ℝ _ _ ht)))
  have hv₀ : (0 : ℂ) ∈ e.source := htriangle (subset_convexHull ℝ _ (by simp))
  have hv₁ : (1 : ℂ) ∈ e.source := htriangle (subset_convexHull ℝ _ (by simp))
  have hv₂ : Complex.I ∈ e.source := htriangle (subset_convexHull ℝ _ (by simp))
  have hr {x : M} (hx : x ∈ e.target) : 0 < ‖e.coordinateVectorField 1 x‖ :=
    (e.inner_alignedOrthonormalFrame_coordinateVectorField_one o hx).2.1
  have hturn := Complex.integral_im_div_sub_add_triangle_exteriorAngle_eq_two_pi
    (z₁ := edgeVelocity[1, Complex.I]) (z₂ := edgeVelocity[0, Complex.I])
    (fun t ht ↦ (hsmooth (by simp) (by simp) t ht).contDiffWithinAt)
    (fun t ht ↦ (hsmooth (by simp) (by simp) t ht).contDiffWithinAt)
    (hi (Or.inr rfl)) (hi (Or.inl rfl))
    (hr (e.map_source hv₀)) (hr (e.map_source hv₁)) (hr (e.map_source hv₂))
    (e.frameVelocityCoordinates_lineMap_I_one_sub o hv₂)
  have hzero := e.integral_im_div_frameVelocityCoordinates_lineMap_zero_one o htriangle
  simpa only [e.angle_frameVelocityCoordinates_corner_one o hv₁,
    e.angle_frameVelocityCoordinates_corner_I o hv₂, e.angle_frameVelocityCoordinates_corner_zero o
      hv₀, hzero, zero_add] using hturn

variable [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace J : M → Type _)]

/-- **Gauss–Bonnet for a coordinate triangle.** The integral of Gaussian curvature over the
triangle, the signed geodesic curvature integrals along its three sides, and the supplements of
its interior angles sum to `2π`. The side from `0` to `I` is subtracted, so the boundary
orientation follows `0`, `1`, `I`, `0`. -/
theorem
 integral_curvature_add_integral_geodesicCurvature_add_exteriorAngle_eq_two_pi_of_coordinateTriangle
    (htriangle : convexHull ℝ ({0, 1, Complex.I} : Set ℂ) ⊆ e.source)
    (hpres : ∀ z ∈ convexHull ℝ ({0, 1, Complex.I} : Set ℂ),
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])) o e z) :
    (∫ x in e '' convexHull ℝ ({0, 1, Complex.I} : Set ℂ),
        (leviCivitaConnection J M).scalarCurvature x / 2 ∂riemannianVolume J M) +
      (∫ t in (0 : ℝ)..1, geodesicCurvature (e ∘ AffineMap.lineMap 0 1)
        (orientedUnitNormal o (e ∘ AffineMap.lineMap 0 1)) t *
        ‖curveVelocity J (e ∘ AffineMap.lineMap 0 1) t‖) +
      (∫ t in (0 : ℝ)..1, geodesicCurvature (e ∘ AffineMap.lineMap 1 Complex.I)
        (orientedUnitNormal o (e ∘ AffineMap.lineMap 1 Complex.I)) t *
        ‖curveVelocity J (e ∘ AffineMap.lineMap 1 Complex.I) t‖) -
      (∫ t in (0 : ℝ)..1, geodesicCurvature (e ∘ AffineMap.lineMap 0 Complex.I)
        (orientedUnitNormal o (e ∘ AffineMap.lineMap 0 Complex.I)) t *
        ‖curveVelocity J (e ∘ AffineMap.lineMap 0 Complex.I) t‖) +
      (Real.pi - angle (-e.coordinateVectorField 1 (e 1))
        (e.coordinateVectorField (Complex.I - 1) (e 1))) +
      (Real.pi - angle (-e.coordinateVectorField (Complex.I - 1) (e Complex.I))
        (-e.coordinateVectorField Complex.I (e Complex.I))) +
      (Real.pi - angle (e.coordinateVectorField Complex.I (e 0))
        (e.coordinateVectorField 1 (e 0))) = 2 * Real.pi := by
  let s := e.alignedOrthonormalFrame o
  let hs := e.isLocalFrameOn_alignedOrthonormalFrame o
  have hedge {a b : ℂ} (ha : a ∈ ({0, 1, Complex.I} : Set ℂ))
      (hb : b ∈ ({0, 1, Complex.I} : Set ℂ)) (hab : a ≠ b) :
      (∫ t in (0 : ℝ)..1, geodesicCurvature (e ∘ AffineMap.lineMap a b)
          (orientedUnitNormal o (e ∘ AffineMap.lineMap a b)) t *
          ‖curveVelocity J (e ∘ AffineMap.lineMap a b) t‖) =
        (∫ t in (0 : ℝ)..1, (deriv (frameVelocityCoordinates s (e ∘ AffineMap.lineMap a b)) t /
          frameVelocityCoordinates s (e ∘ AffineMap.lineMap a b) t).im) +
        pathIntegral (hs.connectionForm (leviCivitaConnection J M) 0 1)
          (e ∘ AffineMap.lineMap a b) 0 1 := by
    have hm (t : ℝ) (ht : t ∈ uIcc 0 1) : AffineMap.lineMap a b t ∈ e.source := by
      rw [uIcc_of_le zero_le_one] at ht
      exact e.lineMap_mem_source_of_triangle htriangle ha hb ht
    have hsplit := hs.integral_geodesicCurvature_mul_norm_curveVelocity_eq (by simp) e.open_target
      (fun _ hx ↦ e.orthonormal_alignedOrthonormalFrame o hx) o
      (fun x _ ↦ e.alignedOrthonormalFrame_one o x)
      (a := 0) (b := 1) (γ := e ∘ AffineMap.lineMap a b)
      (fun t ht ↦ e.map_source (hm t ht))
      (fun t ht ↦ (e.contMDiffAt_comp_lineMap (hm t ht)).of_le (by simp)) (by
        intro t ht
        rw [e.curveVelocity_comp_lineMap (by simp) (hm t ht)]
        exact e.coordinateVectorField_ne_zero (by simp) (sub_ne_zero.mpr hab.symm)
          (e.map_source (hm t ht)))
    exact hsplit
  have hA := e.pathIntegral_connectionForm_triangle o htriangle
    (fun z hz ↦ (e.riemannianVolumeForm_mfderiv_basisOneI_pos o (htriangle hz) (hpres z hz)).le)
  have hT := e.triangle_turning o htriangle hpres
  have h₁I : (1 : ℂ) ≠ Complex.I := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
  rw [hedge (a := 0) (b := 1) (by simp) (by simp) (by simp),
    hedge (a := 1) (b := Complex.I) (by simp) (by simp) h₁I,
    hedge (a := 0) (b := Complex.I) (by simp) (by simp) Complex.I_ne_zero.symm]
  linear_combination hA + hT

end PartialDiffeomorph
