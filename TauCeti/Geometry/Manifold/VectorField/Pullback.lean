/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pullbacks of vector fields with a prescribed value

Let `f : M → N` be a map of manifolds whose differential at `x` is invertible. Every tangent vector
at `x` is the value at `x` of the pullback `VectorField.mpullback I J f X` of a globally defined
smooth vector field `X` on `N`. This is how naturality under `f` of a pointwise tensor, such as a
curvature tensor, is reduced to naturality of an operation on vector fields.

## Main results

* `VectorField.exists_contMDiff_mpullback_apply_eq`: every tangent vector at a point where the
  differential is invertible is the value of the pullback of a smooth vector field.
-/

public section

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- If the differential of `f : M → N` at `x` is invertible, then every tangent vector `u` at `x` is
the value at `x` of the pullback of a smooth vector field on `N`, namely of any smooth field taking
the value `df_x u` at `f x`. -/
theorem VectorField.exists_contMDiff_mpullback_apply_eq {f : M → N} {x : M}
    (hf : (mfderiv I J f x).IsInvertible) (u : TangentSpace I x) :
    ∃ X : Π y : N, TangentSpace J y,
      CMDiff ∞ (T% X) ∧ mpullback I J f X x = u ∧ X (f x) = mfderiv I J f x u := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x u)
  exact ⟨X, hX, by rw [mpullback_apply, hXu, hf.inverse_apply_self], hXu⟩
