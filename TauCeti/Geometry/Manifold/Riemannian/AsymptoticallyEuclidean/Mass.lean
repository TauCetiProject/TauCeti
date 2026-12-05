/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Volume
import TauCeti.Analysis.Normed.Module.Ball.Opens
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Existence of the ADM mass of an asymptotically Euclidean end

Let `φ` be an asymptotically Euclidean end of order `t` of a smooth Riemannian manifold `M` of
dimension `n`, with pulled-back metric coefficients `g_ij`. This file shows that the mass of the
end exists when `t > (n - 2) / 2` and the scalar curvature of `M` is integrable on the end: the
normalized coordinate ADM flux `TauCeti.normalizedCoordinateFlux` of `g_ij` converges as the radius
tends to infinity (`TauCeti.IsAsymptoticallyEuclideanEnd.exists_tendsto_normalizedCoordinateFlux`).

The coordinate form of this statement is
`TauCeti.exists_tendsto_normalizedCoordinateFlux_of_integrableAtFilter`, whose integrability
hypothesis is on the coordinate scalar curvature `TauCeti.coordinateScalarCurvature` of `g_ij`
against Lebesgue measure. Two facts about the end translate the integrability of the scalar
curvature of `M` against its Riemannian volume into that hypothesis.

* **The scalar curvature in end coordinates.** At every point `x` of the exterior of the ball of
  the end, the scalar curvature of the Levi-Civita connection of `M` at `φ x` is the coordinate
  scalar curvature of `g_ij` at `x`
  (`TauCeti.IsAsymptoticallyEuclideanEnd.scalarCurvature_eq_coordinateScalarCurvature`). The end
  is a smooth map with invertible differential from the exterior `U` of the ball, an open
  submanifold of `ℝⁿ`, so it is a local Riemannian isometry from the pulled-back metric on `U`,
  whose scalar curvature is therefore that of `M` along `φ`. On `U` the identity is a chart, in
  which the pulled-back metric has the coefficients `g_ij`, and the scalar curvature in a chart is
  the scalar curvature of the coordinate jet of the metric.
* **The volume of an end.** By the change of variables formula, integrating against the
  Riemannian volume over the image of the end is integrating against the Lebesgue measure weighted
  by the volume density `√(det g)`, which tends to `1`
  (`TauCeti.IsAsymptoticallyEuclideanEnd.integrableAtFilter_coordinateScalarCurvature`).

Integrability of the scalar curvature over all of `M`, as in the positive mass theorem, gives
integrability on the image of every end through `MeasureTheory.Integrable.integrableOn`.

## Main results

* `TauCeti.IsAsymptoticallyEuclideanEnd.scalarCurvature_eq_coordinateScalarCurvature`: the scalar
  curvature of `M` along an end is the coordinate scalar curvature of its metric coefficients.
* `TauCeti.IsAsymptoticallyEuclideanEnd.integrableAtFilter_coordinateScalarCurvature`: if the
  scalar curvature of `M` is integrable on the image of an end of positive order, then the
  coordinate scalar curvature is integrable at infinity.
* `TauCeti.IsAsymptoticallyEuclideanEnd.exists_tendsto_normalizedCoordinateFlux`: **existence of
  the mass** of an end of order `t > (n - 2) / 2` on which the scalar curvature is integrable.

## References

* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Definition 8.2,
  Lemma 9.4 and Theorem 9.6 (existence of the mass).
* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §4.
-/

public section

open Bornology Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

namespace IsAsymptoticallyEuclideanEnd

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **The scalar curvature in end coordinates.** At a point `x` of the exterior of the ball of an
asymptotically Euclidean end `φ`, the scalar curvature of `M` at `φ x` is the coordinate scalar
curvature of the pulled-back metric coefficients at `x`. -/
theorem scalarCurvature_eq_coordinateScalarCurvature (h : IsAsymptoticallyEuclideanEnd I t R φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall 0 R)ᶜ) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature (φ x) =
      coordinateScalarCurvature (pullbackMetricCoeff I φ) x := by
  -- The end, restricted to the exterior `U` of its ball, is smooth with invertible differential.
  let U := normExterior (EuclideanSpace ℝ (Fin n)) R
  have hU : (U : Set (EuclideanSpace ℝ (Fin n))) = (closedBall 0 R)ᶜ := coe_normExterior _ R
  have hxU : x ∈ U := SetLike.mem_coe.mp (hU.symm ▸ hx)
  let f : U → M := φ ∘ Subtype.val
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (∞ + 1) f :=
    h.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun y ↦ hU ▸ y.property
  have hdf (y : U) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I f y =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ y :=
    ContinuousLinearMap.ext fun v ↦ Manifold.mfderiv_comp_subtype_val_apply v
  have hinv (y : U) : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I f y).IsInvertible := by
    rw [hdf]
    exact h.isInvertible_mfderiv y (hU ▸ y.property)
  -- Pull the metric of `M` back to `U`; its scalar curvature at `x` is that of `M` at `φ x`.
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun y : M ↦ TangentSpace I y)
  let gU := g.pullback f hf fun y ↦ (hinv y).injective
  let x' : U := ⟨x, hxU⟩
  have hM : (CovariantDerivative.leviCivitaConnection I M).scalarCurvature (φ x) =
      gU.scalarCurvature x' := by
    rw [g.scalarCurvature_pullback_of_isInvertible hf hinv x']
    exact (g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle.symm _).symm
  -- In the identity chart of `U` the pulled-back metric has the coefficients `g_ij`.
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ :=
    fun z i j ↦ gU.toNondegenerateMetric.chartMetric x' z (b i) (b j)
  have hb (k : Fin n) : b k = EuclideanSpace.single k 1 := by simp [b]
  have hG : G =ᶠ[𝓝 x] pullbackMetricCoeff I φ := by
    filter_upwards [U.isOpen.mem_nhds hxU] with z hz
    ext i j
    rw [pullbackMetricCoeff_apply, ← hdf ⟨z, hz⟩]
    simp only [G, ContMDiffRiemannianMetric.chartMetric_opens_model_space _ _ hz, gU, g, b,
      OrthonormalBasis.coe_toBasis]
    exact ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner f hf _ _ _ _
  have hgram : LinearMap.toMatrix₂ b b (gU.toNondegenerateMetric.chartMetric x' x).toBilinForm =
      Matrix.of fun i j ↦ G x i j := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, Matrix.of_apply]
  have hchart : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x' x' = x :=
    Opens.extChartAt_opens_apply U x' x'
  rw [hM, gU.scalarCurvature_eq_scalarCurvatureOfJet b (mem_extChartAt_source x')
      (by simp), hchart, ← coordinateScalarCurvature_congr_of_eventuallyEq hG,
    coordinateScalarCurvature_def]
  simp only [hgram, G, hb]

section Volume

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Integrability of the scalar curvature in end coordinates.** If the scalar curvature of `M`
is integrable, for the Riemannian volume, on the image of an asymptotically Euclidean end of
positive order, then the coordinate scalar curvature of its metric coefficients is integrable at
infinity for the Lebesgue measure. -/
theorem integrableAtFilter_coordinateScalarCurvature (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ '' (closedBall 0 R)ᶜ) (riemannianVolume I M)) :
    IntegrableAtFilter (coordinateScalarCurvature (pullbackMetricCoeff I φ)) (cobounded _) := by
  -- Outside a large ball `a ≥ R`, the volume density `√(det g)` is at least `1 / 2`.
  have hdens : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin n)),
      (2 : ℝ)⁻¹ ≤ √(pullbackMetricCoeff I φ x).det :=
    ((h.isSymbolAtInfinity_sqrt_det_pullbackMetricCoeff_sub_one ht).tendsto_of_sub
      (neg_lt_zero.2 ht)).eventually (le_mem_nhds (by norm_num))
  obtain ⟨a, -, ha⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1
      (hdens.and (eventually_cobounded_le_norm (R + 1)))
  set s := (closedBall (0 : EuclideanSpace ℝ (Fin n)) a)ᶜ
  have hsR : s ⊆ (closedBall 0 R)ᶜ := fun x hx ↦ by
    simpa using (lt_add_one R).trans_le (ha hx).2
  have hs : MeasurableSet s := measurableSet_closedBall.compl
  -- On `s` the coordinate scalar curvature is the scalar curvature of `M` along the end.
  have heq : EqOn (coordinateScalarCurvature (pullbackMetricCoeff I φ))
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature ∘ φ) s := fun x hx ↦
    (h.scalarCurvature_eq_coordinateScalarCurvature (hsR hx)).symm
  refine ⟨s, (hasBasis_cobounded_compl_closedBall 0).mem_of_mem trivial, ?_, ?_⟩
  · -- The coordinate scalar curvature is continuous where the coefficients are `C²` and positive
    -- definite.
    refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) hs
    have hxR := hsR hx
    refine (continuousAt_coordinateScalarCurvature (fun i j ↦
      (h.contDiffOn_pullbackMetricCoeff i j).contDiffAt
        (isClosed_closedBall.isOpen_compl.mem_nhds hxR)) ?_).continuousWithinAt
    exact (h.posDef_pullbackMetricCoeff hxR).det_pos.ne'
  · -- Compare with the integral over the image of `s`, through the change of variables formula.
    have hcov := h.setLIntegral_riemannianVolume_image hs hsR
      fun y ↦ ‖(CovariantDerivative.leviCivitaConnection I M).scalarCurvature y‖ₑ
    have hfin : ∫⁻ y in φ '' s,
        ‖(CovariantDerivative.leviCivitaConnection I M).scalarCurvature y‖ₑ
          ∂riemannianVolume I M < ⊤ :=
      (hasFiniteIntegral_def _ _).1 (hint.mono_set (image_mono hsR)).hasFiniteIntegral
    rw [hasFiniteIntegral_def]
    calc ∫⁻ x in s, ‖coordinateScalarCurvature (pullbackMetricCoeff I φ) x‖ₑ
        ≤ ∫⁻ x in s, 2 * (ENNReal.ofReal √(pullbackMetricCoeff I φ x).det *
            ‖(CovariantDerivative.leviCivitaConnection I M).scalarCurvature (φ x)‖ₑ) := by
          refine setLIntegral_mono' hs fun x hx ↦ ?_
          rw [heq hx, Function.comp_apply, ← mul_assoc]
          refine le_mul_of_one_le_left bot_le ?_
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.one_le_ofReal.2 (by linarith [(ha hx).1])
      _ = 2 * ∫⁻ y in φ '' s,
            ‖(CovariantDerivative.leviCivitaConnection I M).scalarCurvature y‖ₑ
              ∂riemannianVolume I M := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, hcov]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfin

/-- **Existence of the mass of an asymptotically Euclidean end.** Let `φ` be an asymptotically
Euclidean end of order `t > 0` with `2 t + 2 > n`, that is `t > (n - 2) / 2`, and suppose that the
scalar curvature of `M` is integrable, for the Riemannian volume, on the image of the end. Then the
normalized coordinate ADM flux of its metric coefficients converges as the radius tends to
infinity; the limit is the mass of the end. -/
theorem exists_tendsto_normalizedCoordinateFlux (h : IsAsymptoticallyEuclideanEnd I t R φ)
    (ht : 0 < t) (htn : (n : ℝ) < 2 * t + 2)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ '' (closedBall 0 R)ᶜ) (riemannianVolume I M)) :
    ∃ m, Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 m) :=
  exists_tendsto_normalizedCoordinateFlux_of_integrableAtFilter ht htn
    h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (h.integrableAtFilter_coordinateScalarCurvature ht hint)

end Volume

end IsAsymptoticallyEuclideanEnd

end TauCeti
