/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Velocities of images of integral curves

The image of an integral curve of `X` under a map `f` has velocity `df X`. The map need not send `X`
to a vector field on the target, as it must in `IsMIntegralCurveOn.map_of_mfderiv_eq`, where the
image is again an integral curve.

## Main results

* `TauCeti.Manifold.curveVelocityWithin_comp_of_isMIntegralCurveOn`: the velocity, within a
  parameter set, of the image of an integral curve.
-/

public section

open Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → M} {X : Π y : N, TangentSpace J y} {σ : ℝ → N} {s : Set ℝ}

/-- Let `σ` be an integral curve of `X` on `s`. If `f` is differentiable at `σ t` and `s` has unique
derivatives at `t ∈ s`, then `f ∘ σ` has velocity `df X` at `t`. -/
theorem curveVelocityWithin_comp_of_isMIntegralCurveOn (hσ : IsMIntegralCurveOn σ X s)
    {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hf : MDifferentiableAt J I f (σ t)) :
    curveVelocityWithin I (f ∘ σ) s t = mfderiv J I f (σ t) (X (σ t)) := by
  rw [curveVelocityWithin_map hf hs (hσ t ht).mdifferentiableWithinAt,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) hs]

end TauCeti.Manifold
