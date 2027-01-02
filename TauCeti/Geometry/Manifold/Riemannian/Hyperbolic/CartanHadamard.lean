/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness

/-!
# The exponential map of a simply connected hyperbolic manifold

A hyperbolic metric on a simply connected manifold has nonpositive sectional curvature, so the
Cartan–Hadamard theorem identifies its exponential map at any base point with a smooth
diffeomorphism from the tangent space at that point onto the manifold.

## Main results

* `TauCeti.HyperbolicMetric.cartanHadamardDiffeomorph`: on a simply connected hyperbolic manifold,
  `exp_p : T_p M → M` is a smooth diffeomorphism.
* `TauCeti.HyperbolicMetric.coe_cartanHadamardDiffeomorph`: its underlying map is
  `riemannianExp I M p`.
-/

public section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

namespace HyperbolicMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- On a simply connected hyperbolic manifold, the exponential map at any point is a smooth
diffeomorphism from the tangent space onto the manifold. -/
noncomputable def cartanHadamardDiffeomorph (g : HyperbolicMetric (I := I) (M := M))
    [SimplyConnectedSpace M] (p : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.metric.toRiemannianMetric⟩
    TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.inner, g.metric.contMDiff, g.metric.inner_eq⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := g.complete
  have hK : ∀ x : M, ∀ u w : TangentSpace I x,
      LinearIndependent ℝ ![u, w] →
        (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u w ≤ 0 := by
    intro x u w huw
    have h : (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u w = -1 :=
      ((g.hasConstantSectionalCurvature (I := I) (M := M)).hasSectionalCurvatureAt
          x).sectionalCurvature_eq u w huw
    rw [h]
    norm_num
  exact TauCeti.Manifold.cartanHadamardDiffeomorph hK p

@[simp]
theorem coe_cartanHadamardDiffeomorph (g : HyperbolicMetric (I := I) (M := M))
    [SimplyConnectedSpace M] (p : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.metric.toRiemannianMetric⟩
    ⇑(g.cartanHadamardDiffeomorph p) = riemannianExp I M p := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.inner, g.metric.contMDiff, g.metric.inner_eq⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := g.complete
  simp [HyperbolicMetric.cartanHadamardDiffeomorph]

/-- **The exponential pullback metric of a hyperbolic metric.** On a simply connected hyperbolic
manifold, the pullback of the metric along `exp_p` has the constant-curvature `-1` model form:
radial directions are unchanged and orthogonal directions are scaled by
`curvatureSine (-‖v‖²) 1`, the model sine coefficient. -/
theorem inner_mfderiv_riemannianExp (g : HyperbolicMetric (I := I) (M := M))
    (p : M) (v w z : TangentSpace I p) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.metric.toRiemannianMetric⟩
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z) =
      inner ℝ ((ℝ ∙ v).starProjection w) ((ℝ ∙ v).starProjection z) +
        curvatureSine (-1 * ‖v‖ ^ 2) 1 ^ 2 *
          inner ℝ (w - (ℝ ∙ v).starProjection w) (z - (ℝ ∙ v).starProjection z) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ⟨g.metric.inner, g.metric.contMDiff, g.metric.inner_eq⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := g.complete
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (CovariantDerivative.leviCivitaConnection I M).HasSectionalCurvatureAt
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) (-1) :=
    fun t _ ↦ (g.hasConstantSectionalCurvature (I := I) (M := M)).hasSectionalCurvatureAt _
  have hv : v ∈ expDomain I M p := by
    rw [TauCeti.Manifold.expDomain_eq_univ_of_completeSpace p]
    exact Set.mem_univ v
  exact inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (I := I) (M := M) (p := p) (v := v) (κ := -1) hv hK w z

end HyperbolicMetric

end TauCeti

end

end
