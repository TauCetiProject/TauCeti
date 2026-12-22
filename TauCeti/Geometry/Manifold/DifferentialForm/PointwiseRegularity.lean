/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Regularity of a rough differential form at a point

A form with fixed coefficients in a normed space `G` is differentiable, or `C^n`, at a point if it
is so as a section of the bundle of `G`-valued alternating forms on the tangent spaces.

The predicates are stated for an arbitrary normed space `G`. When `G` is itself a space of
continuous linear maps, such as the endomorphisms of the fibre of a vector bundle, writing out the
section would leave Lean to choose between the trivial bundle with fibre `G` and the bundle of
linear maps between two trivial bundles; the predicates always use the former.

## Main definitions and results

* `TauCeti.RoughForm.IsMDifferentiableAt`, `TauCeti.RoughForm.IsContMDiffAt`: the two predicates.
* `TauCeti.RoughForm.IsMDifferentiableAt.apply_one`: a differentiable one-form takes differentiable
  values on differentiable vector fields.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

/-- A rough form is differentiable at a point if it is so as a section of the bundle of
alternating forms on the tangent spaces. -/
abbrev RoughForm.IsMDifferentiableAt (φ : RoughForm I M G k) (x : M) : Prop :=
  MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] G))
    (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] G) y (φ y)) x

/-- A rough form is `C^n` at a point if it is so as a section of the bundle of alternating forms
on the tangent spaces. -/
abbrev RoughForm.IsContMDiffAt (n : ℕ∞ω) (φ : RoughForm I M G k) (x : M) : Prop :=
  ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] G)) n
    (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] G) y (φ y)) x

/-- A differentiable one-form evaluated on a differentiable vector field is differentiable. -/
theorem RoughForm.IsMDifferentiableAt.apply_one {φ : RoughForm I M G 1} {x : M}
    (hφ : φ.IsMDifferentiableAt x) {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, G) (fun y ↦ φ y ![Y y]) x := by
  have h := MDifferentiableAt.continuousAlternatingMap_bundle_apply (b := id) hφ
    (v := fun (i : Fin 1) y ↦ ![Y y] i) (by intro i; fin_cases i; exact hY)
  exact ((mdifferentiableAt_totalSpace_iff _ _).1 h).2

end TauCeti
