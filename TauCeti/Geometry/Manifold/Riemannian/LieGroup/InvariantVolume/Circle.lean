/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.InvariantVolume
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume

/-!
# The invariant volume of the circle

The invariant metric `dθ²` of the circle is the one for which the velocity of `θ ↦ exp (θ i)` has
length `1`. Its volume is the arclength measure `TauCeti.circleArcLength`, the image of Lebesgue
measure on `AddCircle (2π)`. So the total volume is `2π`. The normalized Haar measure
`TauCeti.haarProb Circle`, which `TauCeti.Lie.inv_smul_invariantVolume` compares with the invariant
volume, is the image of `AddCircle.haarAddCircle` by
`TauCeti.measurePreserving_toCircle_haarAddCircle`.

## Main results

* `TauCeti.Lie.invariantVolume_circle_eq_circleArcLength`: the invariant volume of `dθ²` is the
  arclength measure.
* `TauCeti.Lie.invariantVolume_circle_univ`: the total volume is `2π`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Lie

attribute [local instance] finrank_real_complex_fact'

/-- Translated back to the identity, the velocity of `θ ↦ exp (θ i)` is constant. -/
private theorem mfderiv_inv_mul_curveVelocity_circleExp (t : ℝ) :
    mfderiv (𝓡 1) (𝓡 1) ((Circle.exp t)⁻¹ * ·) (Circle.exp t)
        (curveVelocity (𝓡 1) Circle.exp t) = circleGroupLieAlgebraGenerator := by
  have hexp (x : ℝ) : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp x :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hsub : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hfun : ((Circle.exp t)⁻¹ * ·) ∘ Circle.exp = Circle.exp ∘ fun s : ℝ ↦ s - t := by
    funext s
    simp [Circle.exp_sub, div_eq_inv_mul]
  rw [curveVelocity_apply, circleGroupLieAlgebraGenerator_eq_mfderiv]
  have hleft := mfderiv_comp_apply t (mdifferentiableAt_mul_left (a := (Circle.exp t)⁻¹)) (hexp t)
    (1 : ℝ)
  have hright := mfderiv_comp_apply_of_eq t (hexp 0) hsub.mdifferentiableAt (sub_self t) (1 : ℝ)
  rw [hfun] at hleft
  rw [hsub.mfderiv] at hright
  exact hleft.symm.trans hright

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

end TauCeti.Lie
