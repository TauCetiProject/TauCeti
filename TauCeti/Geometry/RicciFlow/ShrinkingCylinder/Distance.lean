/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Strip
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Distance

/-!
# Intrinsic distance on a shrinking round cylinder strip

On an open strip of the shrinking round cylinder before extinction, intrinsic squared distance
is the sum of the squared axial displacement and the squared spherical angle multiplied by
the square of the sphere radius.

Adapted from [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle InnerProductGeometry Manifold Metric Module
open scoped ContDiff ENNReal Manifold TauCeti

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

local notation "S" => sphere (0 : E) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

/-- In the round model at `t < 1`, intrinsic squared distance on any open strip is the sum
of the scaled angular term and the squared axial displacement. -/
theorem riemannianEDist_shrinkingCylinder_prodIooOpens_sq (hn : 2 ≤ n) {t : ℝ} (ht : t < 1)
    {l r : ℝ} (p q : prodIooOpens S l r) :
    letI : RiemannianBundle (fun x : S × ℝ ↦ TangentSpace P x) :=
      ⟨(shrinkingCylinderMetric (E := E) hn t).toRiemannianMetric⟩
    riemannianEDist P p q ^ 2 =
      ENNReal.ofReal (2 * ((n : ℝ) - 1) * (1 - t)) *
        (ENNReal.ofReal (angle (p.val.1 : E) (q.val.1 : E))) ^ 2 +
        ‖p.val.2 - q.val.2‖ₑ ^ 2 := by
  have hscale : 0 < 2 * ((n : ℝ) - 1) * (1 - t) := two_mul_sub_one_mul_one_sub_pos hn ht
  let g := sphereRoundMetricOfRadius (E := E) (n := n)
    (Real.sqrt (2 * ((n : ℝ) - 1) * (1 - t))) (Real.sqrt_pos.2 hscale)
  have hmodel : shrinkingCylinderMetric (E := E) hn t = g.cylinder := by
    dsimp only [g]
    rw [shrinkingCylinderMetric_eq_rescale_cylinder hn ht, sphereRoundMetricOfRadius_def,
      ContMDiffRiemannianMetric.rescale_const_sqrt_sq _ hscale]
  rw [hmodel, g.cylinder_eq_prodTangentSpace]
  let : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let := instIsContMDiffRiemannianBundle g
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n)) (V := fun x : S ↦ TangentSpace (𝓡 n) x)
  have h := Manifold.riemannianEDist_prodIooOpens_sq (I := 𝓡 n) p q
  have hd := riemannianEDist_sphereRoundMetricOfRadius (by omega : n ≠ 0)
    (Real.sqrt_pos.2 hscale) p.val.1 q.val.1
  rw [g.riemannianEDist_toWithMetric_eq] at hd
  rw [hd, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hscale.le] at h
  rw [ContMDiffRiemannianMetric.prodTangentSpace_riemannianBundle_eq_instRiemannianBundleProd,
    ContMDiffRiemannianMetric.toRiemannianMetric_ofLE,
    TauCeti.toRiemannianMetric_riemannianMetricVectorSpace]
  exact h

end TauCeti
