/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Frame
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionForm

/-!
# Geodesic curvature integral in a moving frame

For a regular arc in an oriented orthonormal frame, the geodesic curvature integral
is the sum of the tangent turning integral and the integral of the connection form.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {s : Fin 2 → Π x : M, TangentSpace I x} {u : Set M} {γ : ℝ → M}

namespace IsLocalFrameOn

variable [T2Space M] [IsManifold I ∞ M]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 1]

/-- Along a regular `C²` arc, the geodesic curvature integral in an oriented orthonormal
frame equals the angular integral of the frame velocity coordinates plus the integral
of its connection form. -/
theorem integral_geodesicCurvature_mul_norm_curveVelocity_eq {n : ℕ∞ω}
    (hs : IsLocalFrameOn I E n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    (ho : ∀ x ∈ u, Orthonormal ℝ (fun i ↦ s i x))
    (o : TauCeti.Manifold.Orientation I M (Fin 2))
    (hor : ∀ x ∈ u, s 1 x = (letI := o.fact_finrank_tangentSpace x
      (o.orientationAt x).rightAngleRotation (s 0 x)))
    {a b : ℝ} (hγu : MapsTo γ (uIcc a b) u)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (hreg : ∀ t ∈ uIcc a b, curveVelocity I γ t ≠ 0) :
    (∫ t in a..b, geodesicCurvature γ (orientedUnitNormal o γ) t * ‖curveVelocity I γ t‖) =
      (∫ t in a..b, (deriv (frameVelocityCoordinates s γ) t /
        frameVelocityCoordinates s γ t).im) +
      pathIntegral (hs.connectionForm (leviCivitaConnection I M) 0 1) γ a b := by
  let z := frameVelocityCoordinates s γ
  let α := hs.connectionForm (leviCivitaConnection I M) 0 1
  have hn₁ : 1 ≤ n := (by norm_num : (1 : ℕ∞ω) ≤ 2).trans hn
  have hz (t : ℝ) (ht : t ∈ uIcc a b) : ContDiffAt ℝ 1 z t :=
    contDiffAt_frameVelocityCoordinates
      (fun i ↦ ((hs.contMDiffAt hu (hγu ht) i).of_le hn₁).comp t
        ((hγ t ht).of_le (by norm_num)))
      (hγ t ht)
  have hz₀ (t : ℝ) (ht : t ∈ uIcc a b) : z t ≠ 0 :=
    (frameVelocityCoordinates_eq_zero_iff
      (hs.generating (hγu ht) Submodule.mem_top)).not.mpr (hreg t ht)
  have hturn : IntervalIntegrable (fun t ↦ (deriv z t / z t).im) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (Complex.continuous_im.continuousAt.comp
      (((hz t ht).continuousAt_deriv one_ne_zero).div (hz t ht).continuousAt
        (hz₀ t ht))).continuousWithinAt
  have htuple (t : ℝ) : (![curveVelocity I γ t] : Fin 1 → TangentSpace I (γ t)) =
      fun _ ↦ curveVelocity I γ t := by
    funext i
    fin_cases i
    rfl
  have hform : IntervalIntegrable (fun t ↦ α (γ t) ![curveVelocity I γ t]) volume a b := by
    have hc (t : ℝ) (ht : t ∈ uIcc a b) := continuousAt_apply_curveVelocity
      (φ := α) ((hs.contMDiffAt_connectionForm_zero_one
        (cov := leviCivitaConnection I M) hn hu (hγu ht)).of_le (by simp))
      ((hγ t ht).of_le (by norm_num))
    have ha : ContinuousOn (fun t ↦ α (γ t) fun _ ↦ curveVelocity I γ t) (uIcc a b) :=
      fun t ht ↦ (hc t ht).continuousWithinAt
    simpa only [htuple] using ha.intervalIntegrable
  calc
    _ = ∫ t in a..b, (deriv z t / z t).im + α (γ t) ![curveVelocity I γ t] := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hγ₁ := (hγ t ht).mdifferentiableAt (by norm_num)
      apply hs.geodesicCurvature_mul_norm_curveVelocity_eq (hγu ht)
      · exact fun i ↦ (hs.contMDiffAt hu (hγu ht) i).mdifferentiableAt
          (zero_lt_one.trans_le hn₁).ne'
      · filter_upwards [hγ₁.continuousAt (hu.mem_nhds (hγu ht))] with r hr
        exact ho _ hr
      · exact hor _ (hγu ht)
      · exact hγ₁
      · exact (hγ t ht).differentiableAt_sectionCoord_curveVelocity
    _ = _ := by
      rw [intervalIntegral.integral_add hturn hform, pathIntegral_def]
      simp only [htuple, z, α]

end IsLocalFrameOn
