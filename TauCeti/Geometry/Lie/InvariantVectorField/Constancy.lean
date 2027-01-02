/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Functions on a Lie group with vanishing invariant derivatives

The left-invariant vector fields span every tangent space of a Lie group, so a differentiable
function on a real Lie group is locally constant exactly when all its derivatives along
left-invariant vector fields vanish. The group need not be connected, and a locally constant
function need not be constant.

## Main results

* `TauCeti.isLocallyConstant_iff_frameDeriv_mulInvariantVectorField_eq_zero`: a differentiable
  function on a Lie group is locally constant if and only if `R_X f = 0` for all `X`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I 1 G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A differentiable function on a Lie group is locally constant if and only if all its
derivatives along left-invariant vector fields vanish.** -/
theorem isLocallyConstant_iff_frameDeriv_mulInvariantVectorField_eq_zero {f : G → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f) :
    IsLocallyConstant f ↔
      ∀ X : GroupLieAlgebra I G, frameDeriv I mulInvariantVectorField X f = 0 := by
  refine ⟨fun h X ↦ h.frameDeriv_eq_zero _ X, fun h ↦
    hf.isLocallyConstant_of_mfderiv_eq_zero fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  obtain ⟨X, rfl⟩ := (mulInvariantVectorFieldEquiv I g).surjective v
  have hX := congrFun (h X) g
  rw [frameDeriv_apply, ← mulInvariantVectorFieldEquiv_apply] at hX
  exact hX

end TauCeti
