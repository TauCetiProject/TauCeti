/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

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
* `TauCeti.RoughForm.IsContMDiffAt.isMDifferentiableAt`: a `C^n` form with `n ≠ 0` is
  differentiable.
* `TauCeti.RoughForm.IsMDifferentiableAt.clm_compContinuousAlternatingMap`: a differentiable
  family of continuous linear maps on the coefficients takes a differentiable form to one.
* `TauCeti.RoughForm.IsMDifferentiableAt.apply_vectorField`: a differentiable form takes
  differentiable values on differentiable vector fields;
  `TauCeti.RoughForm.IsMDifferentiableAt.apply_one` is the case of a one-form.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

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

/-- A form that is `C^n` at a point, with `n ≠ 0`, is differentiable there. -/
theorem RoughForm.IsContMDiffAt.isMDifferentiableAt {n : ℕ∞ω} {φ : RoughForm I M G k} {x : M}
    (hφ : φ.IsContMDiffAt n x) (hn : n ≠ 0) : φ.IsMDifferentiableAt x :=
  ContMDiffAt.mdifferentiableAt hφ hn

/-- A form agreeing near a point with a differentiable form is differentiable there. -/
theorem RoughForm.IsMDifferentiableAt.congr_of_eventuallyEq {φ ψ : RoughForm I M G k} {x : M}
    (hφ : φ.IsMDifferentiableAt x) (h : ∀ᶠ y in 𝓝 x, ψ y = φ y) : ψ.IsMDifferentiableAt x :=
  MDifferentiableAt.congr_of_eventuallyEq hφ (h.mono fun y hy ↦ congrArg (TotalSpace.mk' _ y) hy)

/-- The difference of two differentiable forms is differentiable. -/
theorem RoughForm.IsMDifferentiableAt.sub {φ ψ : RoughForm I M G k} {x : M}
    (hφ : φ.IsMDifferentiableAt x) (hψ : ψ.IsMDifferentiableAt x) :
    (φ - ψ).IsMDifferentiableAt x :=
  mdifferentiableAt_sub_section hφ hψ

/-- Composing the values of a differentiable form with a differentiable family of continuous linear
maps on the coefficients gives a differentiable form. -/
theorem RoughForm.IsMDifferentiableAt.clm_compContinuousAlternatingMap {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {φ : RoughForm I M G k} {L : M → G →L[ℝ] G'} {x : M}
    (hφ : φ.IsMDifferentiableAt x) (hL : MDifferentiableAt I 𝓘(ℝ, G →L[ℝ] G') L x) :
    RoughForm.IsMDifferentiableAt (I := I)
      (fun y ↦ (L y).compContinuousAlternatingMap (φ y)) x := by
  rw [RoughForm.IsMDifferentiableAt, mdifferentiableAt_continuousAlternatingMap_bundle] at hφ ⊢
  have hL' := hL.compContinuousAlternatingMapCLM (F₁ := E) (ι := Fin k)
  refine ⟨mdifferentiableAt_id,
    (hL'.clm_apply hφ.2).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)⟩
  ext v
  simp [ContinuousAlternatingMap.inCoordinates]

/-- A differentiable form evaluated on differentiable vector fields is differentiable. -/
theorem RoughForm.IsMDifferentiableAt.apply_vectorField {φ : RoughForm I M G k} {x : M}
    (hφ : φ.IsMDifferentiableAt x) {V : Fin k → Π y : M, TangentSpace I y}
    (hV : ∀ i, MDiffAt (T% (V i)) x) :
    MDifferentiableAt I 𝓘(ℝ, G) (fun y ↦ φ y (V · y)) x :=
  (Bundle.Trivial.mdifferentiableAt_mk_iff.1
    (MDifferentiableAt.continuousAlternatingMap_bundle_apply (b := id) hφ hV)).2

/-- A differentiable one-form evaluated on a differentiable vector field is differentiable. -/
theorem RoughForm.IsMDifferentiableAt.apply_one {φ : RoughForm I M G 1} {x : M}
    (hφ : φ.IsMDifferentiableAt x) {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I 𝓘(ℝ, G) (fun y ↦ φ y ![Y y]) x :=
  hφ.apply_vectorField (V := fun i y ↦ ![Y y] i) fun i ↦ by fin_cases i; exact hY

end TauCeti
