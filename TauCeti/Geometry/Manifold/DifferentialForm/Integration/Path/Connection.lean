/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# A one-form along a curve

Evaluation of a smooth vector-valued one-form on the velocity of a C¹ curve
gives a continuous function of its parameter.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  (γ : C^1⟮𝓘(ℝ, ℝ), ℝ; J, M⟯)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold J 1 M]
  (A : SmoothForm J M F 1)

/-- Spatial component of a one-form on the parameter line. -/
def connectionAlong : C(ℝ, F) :=
  ⟨fun x ↦ A.val (γ x) fun _ ↦ Manifold.curveVelocity J γ x,
    (A.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity γ.contMDiff⟩

@[simp] theorem connectionAlong_apply (x : ℝ) :
    connectionAlong γ A x = A.val (γ x) fun _ ↦ Manifold.curveVelocity J γ x :=
  (rfl)

end TauCeti
