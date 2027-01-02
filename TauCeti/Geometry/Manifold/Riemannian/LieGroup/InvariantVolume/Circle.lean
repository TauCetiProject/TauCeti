/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.AdInvariantInner.Volume
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.InvariantVolume.Basic
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume

/-!
# The invariant volume of the circle

The invariant metric `dθ²` of the circle is the one for which the velocity of `θ ↦ exp (θ i)` has
length `1`. Its volume is the arclength measure `TauCeti.circleArcLength`, the image of Lebesgue
measure on `AddCircle (2π)`. So the total volume is `2π`. This agrees with
`TauCeti.haarProb_circle_eq_normalizedCircleArcLength`, by which the normalized Haar measure of the
circle is the arclength measure divided by `2π`.

## Main results

* `TauCeti.Lie.invariantVolume_circle_eq_circleArcLength`: the invariant volume of `dθ²` is the
  arclength measure.
* `TauCeti.Lie.invariantVolume_circle_univ`: the total volume is `2π`.
* `TauCeti.AdInvariantInner.volume_circle`: the same as the volume of the circle for an invariant
  inner product.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Lie

attribute [local instance] finrank_real_complex_fact'

variable (b : GroupLieAlgebra (𝓡 1) Circle →L[ℝ] GroupLieAlgebra (𝓡 1) Circle →L[ℝ] ℝ)
  (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
  (hb : b circleGroupLieAlgebraGenerator circleGroupLieAlgebraGenerator = 1)

include hb in
/-- The volume of the invariant metric `dθ²` of the circle, in which `θ ↦ exp (θ i)` has unit speed,
is the arclength measure. -/
theorem invariantVolume_circle_eq_circleArcLength :
    invariantVolume b hsymm hpos = circleArcLength := by
  let g := leftInvariantMetric (I := 𝓡 1) (G := Circle) (m := 0) (n := 1) (by simp) b hsymm hpos
  let : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [invariantVolume_def]
  refine riemannianVolume_eq_circleArcLength_of_norm_curveVelocity_circleExp fun t ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
  refine (leftInvariantMetric_inner _ b hsymm hpos (Circle.exp t) _ _).trans ?_
  rw [mfderiv_inv_mul_curveVelocity_circleExp, hb]

include hb in
/-- **The circle has volume `2π`** for the invariant metric `dθ²`. -/
theorem invariantVolume_circle_univ :
    invariantVolume b hsymm hpos univ = ENNReal.ofReal (2 * π) := by
  rw [invariantVolume_circle_eq_circleArcLength b hsymm hpos hb, circleArcLength_univ]

/-- **The circle has volume `2π`** for the invariant inner product in which the velocity of
`θ ↦ exp (θ i)` at `0` has length `1`. -/
theorem _root_.TauCeti.AdInvariantInner.volume_circle (B : AdInvariantInner (𝓡 1) Circle)
    (hB : B.form circleGroupLieAlgebraGenerator circleGroupLieAlgebraGenerator = 1) :
    B.volume = 2 * π := by
  rw [B.volume_def, measureReal_def, invariantVolume_circle_univ B.form B.symm B.pos hB,
    ENNReal.toReal_ofReal (by positivity)]

end TauCeti.Lie
