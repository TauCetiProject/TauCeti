/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic

/-!
# Invariant vector fields form a global frame

Left translation identifies the Lie algebra of a Lie group `G` with every tangent space
(`TauCeti.mulInvariantVectorFieldEquiv`). Hence the left-invariant vector fields of a basis of the
Lie algebra form a basis of the tangent space at every point, and they are smooth
(`contMDiff_mulInvariantVectorField_infty`): they are a smooth global frame of `G`.

## Main results

* `TauCeti.isLocalFrameOn_mulInvariantVectorField`: the invariant vector fields of a basis of the
  Lie algebra are a smooth frame of the tangent bundle on all of `G`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I ∞ G]
  {ι : Type*}

/-- **Invariant vector fields form a global frame.** The invariant vector fields of a basis of
the Lie algebra are a smooth frame of the tangent bundle on all of `G`. -/
theorem isLocalFrameOn_mulInvariantVectorField (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G)) :
    IsLocalFrameOn I E ∞ (fun j ↦ mulInvariantVectorField (b j)) Set.univ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hb (g : G) : (fun j ↦ mulInvariantVectorField (b j) g) =
      b.map (mulInvariantVectorFieldEquiv I g).toLinearEquiv := by
    funext j
    simp
  exact
    { linearIndependent := fun {g} _ ↦ by rw [hb g]; exact Module.Basis.linearIndependent _
      generating := fun {g} _ ↦ by rw [hb g, Module.Basis.span_eq]
      contMDiffOn := fun j ↦ (contMDiff_mulInvariantVectorField_infty (b j)).contMDiffOn }

end TauCeti
