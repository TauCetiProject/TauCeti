/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.UnitField
public import TauCeti.Geometry.Manifold.Riemannian.Curve.MetricVariation
public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Slope

/-!
# The signed tangent of a round ramp graph

The oriented angular field is normalized by the radius. On the canonical graph, the component
along this field agrees with the radius divided by the product speed.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 19.12.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Ramp/InitialBounds.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Ramp/Slope/Ramp/InitialBounds.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The signed component for the increasing angular field is the canonical graph slope. -/
theorem curveTangentComponent_roundCircleUnitField_circleRampCurve
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {r t x : ℝ} (hr : 0 < r) {γ : Circle → M}
    (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp x)) :
    curveTangentComponent
      (fun s ↦ (roundCircleMetricOfRadius hr).prodTangentSpace (g s))
      (prodVectorField (roundCircleUnitField r) (0 : ∀ q : M, TangentSpace I q))
      (fun _ ↦ circleRampCurve γ) t x = circleRampSlope (g t) hr γ x := by
  let gC := roundCircleMetricOfRadius hr
  let G := fun s ↦ gC.prodTangentSpace (g s)
  let : RiemannianBundle (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
    ⟨(G t).toRiemannianMetric⟩
  let p := circleRampCurve γ x
  let v := curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) x
  let B : ∀ q : Circle, TangentSpace (𝓡 1) q := roundCircleUnitField r
  let w : EuclideanSpace ℝ (Fin 1) := curveVelocity (𝓡 1) Circle.exp x
  have hg : (⟨(G t).toRiemannianMetric⟩ : RiemannianBundle
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _)) = circleRampBundle (g t) hr := by
    exact (gC.prodTangentSpace_riemannianBundle_eq_instRiemannianBundleProd (g t)).trans
      (circleRampBundle_eq_riemannianBundleProd (g t) hr).symm
  have hv : (tangentSpaceProdEquiv p v).1 = w :=
    congrArg Prod.fst (tangentSpaceProdEquiv_curveVelocity_circleRampCurve hγ)
  have hround : gC.inner p.1 w (B p.1) = r := by
    have hpt : p.1 = Circle.exp x := congrArg Prod.fst (circleRampCurve_apply γ x)
    have hsq : gC.inner (Circle.exp x) w w = r ^ 2 :=
      sphereRoundMetricOfRadius_inner_curveVelocity_circleExp hr x
    let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) := ⟨gC.toRiemannianMetric⟩
    have hunit : (B p.1 : EuclideanSpace ℝ (Fin 1)) = B (Circle.exp x) :=
      congrArg (fun q ↦ (B q : EuclideanSpace ℝ (Fin 1))) hpt
    have hpair : gC.inner p.1 w (B p.1) =
        gC.inner (Circle.exp x) w (roundCircleUnitField r (Circle.exp x)) :=
      TauCeti.inner_tangentSpace_congr (I := 𝓡 1) hpt (rfl : w = w) hunit
    refine hpair.trans
      ((congrArg (gC.inner (Circle.exp x) w) (roundCircleUnitField_exp r x)).trans ?_)
    rw [map_smul, smul_eq_mul, hsq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  have hp : (G t).inner p v (prodVectorField B (0 : ∀ q : M, TangentSpace I q) p) = r :=
    (gC.prodTangentSpace_inner_prodVectorField_zero (g t) B p v).trans
      ((congrArg (fun u ↦ gC.inner p.1 u (B p.1)) hv).trans hround)
  rw [curveTangentComponent_def, circleRampSlope_def]
  calc
    _ = r / movingCurveSpeed G (fun _ ↦ circleRampCurve γ) t x :=
      congrArg (· / movingCurveSpeed G (fun _ ↦ circleRampCurve γ) t x) hp
    _ = r / ‖v‖ := congrArg (r / ·) (movingCurveSpeed_eq_norm (g := G))
    _ = _ := congrArg (r / ·) (congrArg (fun b : RiemannianBundle
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) ↦ letI := b; ‖v‖) hg)

end TauCeti.Manifold
