/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Smoothness
public import TauCeti.Geometry.Manifold.VectorField.Frame.Operations
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Right differentiation along exponential lines

Let `G` be a real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`. For `X` in `𝔤` the right
differentiation `R_X`, the derivative along the left-invariant vector field of `X`, is the
derivative along the lines `t ↦ g exp(tX)`. This file states this at every time `t`.

## Main results

* `MDifferentiableAt.hasDerivAt_apply_mul_mulInvariantExp_smul`:
  `d/dt b (g exp(tX)) = R_X b (g exp(tX))`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Right differentiation is the derivative along right exponential lines**, at every time:
`d/dt b (g exp(tX)) = R_X b (g exp(tX))`, if `b` is differentiable at `g exp(tX)`. -/
theorem _root_.MDifferentiableAt.hasDerivAt_apply_mul_mulInvariantExp_smul {b : G → F}
    {X : GroupLieAlgebra I G} {g : G} {t : ℝ}
    (hb : MDifferentiableAt I 𝓘(ℝ, F) b (g * mulInvariantExp (I := I) (G := G) (t • X))) :
    HasDerivAt (fun s : ℝ ↦ b (g * mulInvariantExp (I := I) (G := G) (s • X)))
      (frameDeriv I mulInvariantVectorField X b
        (g * mulInvariantExp (I := I) (G := G) (t • X))) t := by
  rw [frameDeriv_apply]
  exact hb.hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul

end TauCeti
