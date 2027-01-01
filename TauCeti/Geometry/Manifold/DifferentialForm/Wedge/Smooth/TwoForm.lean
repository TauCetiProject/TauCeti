/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# The wedge of a smooth two-form and a smooth one-form

For a two-form `φ` and a one-form `ψ` with values in normed spaces, paired by a continuous bilinear
map `μ`, the three-form `μ(φ ∧ ψ)` takes on three tangent vectors the value

`μ(φ(u, v), ψ(w)) - μ(φ(u, w), ψ(v)) + μ(φ(v, w), ψ(u))`

(`TauCeti.SmoothForm.wedgeWith_apply_two_one`). This is the pointwise formula
`ContinuousAlternatingMap.pairedWedge_apply_two_one`, in the determinant normalization of the wedge.
In the other order, for a one-form `φ` and a two-form `ψ`, the value is

`μ(φ(u), ψ(v, w)) - μ(φ(v), ψ(u, w)) + μ(φ(w), ψ(u, v))`

(`TauCeti.SmoothForm.wedgeWith_apply_one_two`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product in the determinant normalization).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [IsManifold I 1 M]

/-- Evaluation of the smooth paired wedge of a two-form and a one-form. -/
theorem wedgeWith_apply_two_one (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ 2)
    (ψ : SmoothForm I M F₂ 1) (x : M) (u v w : TangentSpace I x) :
    (wedgeWith μ φ ψ).val x ![u, v, w] =
      μ (φ.val x ![u, v]) (ψ.val x ![w]) - μ (φ.val x ![u, w]) (ψ.val x ![v]) +
        μ (φ.val x ![v, w]) (ψ.val x ![u]) := by
  rw [coe_wedgeWith, RoughForm.wedgeWith_apply']
  -- The tangent spaces are the model space `E` by definition, and the pointwise formula uses its
  -- norm.
  exact ContinuousAlternatingMap.pairedWedge_apply_two_one (E := E) μ (φ.val x) (ψ.val x) u v w

/-- Evaluation of the smooth paired wedge of a one-form and a two-form. -/
theorem wedgeWith_apply_one_two (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ 1)
    (ψ : SmoothForm I M F₂ 2) (x : M) (u v w : TangentSpace I x) :
    (wedgeWith μ φ ψ).val x ![u, v, w] =
      μ (φ.val x ![u]) (ψ.val x ![v, w]) - μ (φ.val x ![v]) (ψ.val x ![u, w]) +
        μ (φ.val x ![w]) (ψ.val x ![u, v]) := by
  rw [coe_wedgeWith, RoughForm.wedgeWith_apply']
  -- As above, the tangent spaces are the model space `E` by definition.
  exact ContinuousAlternatingMap.pairedWedge_apply_one_two (E := E) μ (φ.val x) (ψ.val x) u v w

end TauCeti.SmoothForm
