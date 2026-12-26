/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Parametric

/-!
# Parameter derivatives of one-parameter families of vector fields

Let `W_s` be a one-parameter family of vector fields on `M` which is jointly `C^n` in `(s, y)` at
`(t, x)`, as a map into the tangent bundle. This file shows that the parameter derivative
`y ↦ ∂ₛ W_s(y)` at `s = t` is read, in the tangent-bundle trivialization at `x`, by the parameter
derivative of the coordinates of `W_s`, and deduces that it is a `C^m` vector field at `x` for
`m + 1 ≤ n`.

## Main results

* `TauCeti.Manifold.eventually_deriv_eq_trivializationAt_symm`: near `x`, the parameter derivative
  of `W_s` is the vector with coordinates the parameter derivative of the coordinates of `W_s`.
* `TauCeti.Manifold.contMDiffAt_deriv_vectorField_of_contMDiffAt`: the parameter derivative of a
  jointly `C^n` family of vector fields is `C^m` for `m + 1 ≤ n`.
-/

public section

noncomputable section

open Bundle Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {W : ℝ → Π y : M, TangentSpace I y} {t : ℝ} {x : M}

/-- Near `x`, the parameter derivative of a family of vector fields which is jointly `C¹` at
`(t, x)` is read, in the trivialization at `x`, by the parameter derivative of its coordinates. -/
theorem eventually_deriv_eq_trivializationAt_symm {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x)) :
    ∀ᶠ y in 𝓝 x, deriv (fun s ↦ W s y) t = (trivializationAt E (TangentSpace I) x).symm y
      (deriv (fun s ↦ (trivializationAt E (TangentSpace I) x ⟨y, W s y⟩).2) t) := by
  let (y : M) : NormedAddCommGroup (TangentSpace I y) := inferInstanceAs (NormedAddCommGroup E)
  let (y : M) : NormedSpace ℝ (TangentSpace I y) := inferInstanceAs (NormedSpace ℝ E)
  let : FiberBundle E (TangentSpace I : M → Type _) := TangentSpace.fiberBundle
  let : VectorBundle ℝ E (TangentSpace I : M → Type _) := TangentSpace.vectorBundle
  exact @eventually_deriv_section_eq_trivializationAt_symm E _ _ H _ I M _ _ _ E _ _
    (TangentSpace I) _ _ _ TangentSpace.fiberBundle TangentSpace.vectorBundle W t x n hn hW

/-- **Regularity of the parameter derivative of a family of vector fields.** If a family `W_s` of
vector fields is jointly `C^n` in `(s, y)` at `(t, x)` as a map into the tangent bundle, then its
parameter derivative `y ↦ ∂ₛ W_s(y)` at `s = t` is a `C^m` vector field at `x` whenever
`m + 1 ≤ n`. -/
theorem contMDiffAt_deriv_vectorField_of_contMDiffAt {m n : WithTop ℕ∞}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x)) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) m
      (fun y ↦ TotalSpace.mk' E y (deriv (fun s ↦ W s y) t)) x := by
  let (y : M) : NormedAddCommGroup (TangentSpace I y) := inferInstanceAs (NormedAddCommGroup E)
  let (y : M) : NormedSpace ℝ (TangentSpace I y) := inferInstanceAs (NormedSpace ℝ E)
  let : FiberBundle E (TangentSpace I : M → Type _) := TangentSpace.fiberBundle
  let : VectorBundle ℝ E (TangentSpace I : M → Type _) := TangentSpace.vectorBundle
  exact @contMDiffAt_deriv_section_of_contMDiffAt E _ _ H _ I M _ _ _ E _ _
    (TangentSpace I) _ _ _ TangentSpace.fiberBundle TangentSpace.vectorBundle W t x m n hW hmn

end TauCeti.Manifold
