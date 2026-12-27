/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Rays
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Exponential

/-!
# Normal coordinates for a metric satisfying the radial Gauss identity

For a smooth Riemannian metric on a finite-dimensional real normed space, the radial Gauss
identity makes the exponential at the copied origin everywhere defined and equal to the model
identification. Every tangent ball of positive radius at that point is a normal domain.

## Main results

* `mem_expDomain_withMetric_zero_of_gauss`: every tangent vector belongs to the domain.
* `riemannianExp_withMetric_zero_eq_toWithMetric_of_gauss`: the copy's exponential formula.
* `isNormalDomain_ball_withMetric_zero_of_gauss`: tangent balls are normal at the copied origin.
* `mem_withMetric_ball_iff`: intrinsic balls agree with the original tangent balls when the
  metric at the origin induces the original norm.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Manifold Metric Set TopologicalSpace TauCeti.WithMetric
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)}

local notation "J" => 𝓘(ℝ, F)
local notation "X" => WithMetric G

-- The tangent fiber of the metric copy has a different norm, but its vectors are model vectors.
omit [FiniteDimensional ℝ F] in
private theorem cast_withMetric_zero (w : TangentSpace J (toWithMetric G 0)) :
    tangentSpaceCastModel J (toWithMetric G 0) w = (w : F) := rfl

omit [FiniteDimensional ℝ F] in
private theorem metricCoeff_gauss_of_gauss
    (hgauss : ∀ x w : F, G.inner x x w = G.inner 0 x w) :
    letI : RiemannianBundle (fun y : F ↦ TangentSpace J y) := ⟨G.toRiemannianMetric⟩
    ∀ x w : F, metricCoeff F x x w = metricCoeff F 0 x w := by
  let _ : RiemannianBundle (fun y : F ↦ TangentSpace J y) := ⟨G.toRiemannianMetric⟩
  intro x w
  rw [metricCoeff_of_metric G.toRiemannianMetric x x w,
    metricCoeff_of_metric G.toRiemannianMetric 0 x w]
  exact hgauss x w

/-- The exponential at the copied origin is defined on every tangent vector when the metric
satisfies the radial Gauss identity. -/
theorem mem_expDomain_withMetric_zero_of_gauss
    (hgauss : ∀ x v : F, G.inner x x v = G.inner 0 x v)
    (v : TangentSpace J (toWithMetric G 0)) :
    v ∈ expDomain J X (toWithMetric G 0) := by
  let _ : RiemannianBundle (fun x : F ↦ TangentSpace J x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle J ∞ F
      (fun x : F ↦ TangentSpace J x) := Bundle.instIsContMDiffRiemannianBundle G
  refine (WithMetric.mem_expDomain_toWithMetric_iff G 0 v).2 ?_
  rw [expDomain_zero_eq_univ_of_gauss (metricCoeff_gauss_of_gauss hgauss)]
  exact mem_univ _

/-- The exponential at the copied origin sends each tangent vector to its model vector
when the metric satisfies the radial Gauss identity. -/
theorem riemannianExp_withMetric_zero_eq_toWithMetric_of_gauss
    (hgauss : ∀ x v : F, G.inner x x v = G.inner 0 x v)
    (v : TangentSpace J (toWithMetric G 0)) :
    riemannianExp J X (toWithMetric G 0) v =
        toWithMetric G (tangentSpaceCastModel J (toWithMetric G 0) v) := by
  let _ : RiemannianBundle (fun x : F ↦ TangentSpace J x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle J ∞ F
      (fun x : F ↦ TangentSpace J x) := Bundle.instIsContMDiffRiemannianBundle G
  apply ofWithMetric_injective (g := G)
  rw [WithMetric.ofWithMetric_riemannianExp_toWithMetric G 0 v,
    ofWithMetric_toWithMetric, mfderiv_ofWithMetric_apply, cast_withMetric_zero]
  exact congrFun (riemannianExp_zero_eq_id_of_gauss (metricCoeff_gauss_of_gauss hgauss)) (v : F)

/-- At zero, the copied metric induces the original tangent norm. -/
theorem norm_tangent_withMetric_zero (hG0 : ∀ v : F, G.inner 0 v v = ‖v‖ ^ 2)
    (v : TangentSpace J (toWithMetric G 0)) :
    ‖v‖ = ‖tangentSpaceCastModel J (toWithMetric G 0) v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric, cast_withMetric_zero]
  exact hG0 (v : F)

/-- A metric satisfying the radial Gauss identity makes each positive tangent ball at the
copied origin a normal domain. -/
theorem isNormalDomain_ball_withMetric_zero_of_gauss {ρ : ℝ} (hρ : 0 < ρ)
    (hgauss : ∀ x v : F, G.inner x x v = G.inner 0 x v) :
    IsNormalDomain J X (toWithMetric G 0) (ball 0 ρ) := by
  let _ : RiemannianBundle (fun x : F ↦ TangentSpace J x) := ⟨G.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle J ∞ F
      (fun x : F ↦ TangentSpace J x) := Bundle.instIsContMDiffRiemannianBundle G
  refine ((WithMetric.riemannianIsometry G).isNormalDomain_ball_iff (toWithMetric G 0) ρ).1 ?_
  rw [coe_riemannianIsometry, ofWithMetric_toWithMetric]
  exact (isNormalDomain_univ_zero_of_gauss (metricCoeff_gauss_of_gauss hgauss)).ball
    (subset_univ _) hρ

section Distance

/-- The intrinsic distance on the model space equipped with the copied metric. -/
noncomputable local instance : MetricSpace X := TauCeti.MetricSpace.ofRiemannianMetric J X

/-- For a metric with the radial Gauss identity that induces the original norm at zero,
the intrinsic distance from the copied origin equals the original norm. -/
theorem dist_toWithMetric_zero
    (hG0 : ∀ v : F, G.inner 0 v v = ‖v‖ ^ 2)
    (hgauss : ∀ x v : F, G.inner x x v = G.inner 0 x v)
    (v : F) : dist (toWithMetric G 0) (toWithMetric G v) = ‖v‖ := by
  let o := toWithMetric G 0
  let w := (tangentSpaceCastModel J o).symm v
  have hn : ‖w‖ = ‖v‖ := by
    rw [norm_tangent_withMetric_zero hG0 w,
      ContinuousLinearEquiv.apply_symm_apply]
  have hρ : 0 < ‖v‖ + 1 := by positivity
  have hw : w ∈ ball 0 (‖v‖ + 1) := mem_ball_zero_iff.mpr (by rw [hn]; linarith)
  have hnormal := isNormalDomain_ball_withMetric_zero_of_gauss hρ hgauss
  have hd := hnormal.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw
  have hcast : tangentSpaceCastModel J (toWithMetric G 0) w = v :=
    (tangentSpaceCastModel J o).apply_symm_apply v
  have he := riemannianExp_withMetric_zero_eq_toWithMetric_of_gauss hgauss w
  rw [hcast] at he
  rw [hn, he] at hd
  exact hd

/-- The intrinsic open ball at the copied zero agrees with the original tangent ball. -/
theorem mem_withMetric_ball_iff {ρ : ℝ}
    (hG0 : ∀ v : F, G.inner 0 v v = ‖v‖ ^ 2)
    (hgauss : ∀ x v : F, G.inner x x v = G.inner 0 x v) (x : X) :
    x ∈ ball (toWithMetric G 0) ρ ↔ x.ofWithMetric ∈ ball 0 ρ := by
  rw [mem_ball', mem_ball_zero_iff, ← toWithMetric_ofWithMetric G x,
    dist_toWithMetric_zero hG0 hgauss, ofWithMetric_toWithMetric]

end Distance

end TauCeti.Manifold
