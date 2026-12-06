/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Inner products of sections for a bundled `C^n` metric

For an explicit `C^n` Riemannian metric `g` on a vector bundle, the inner product
`y ↦ g y (a y, b y)` of two `C^n` sections is a `C^n` function, within a set, at a point, on a
set and globally (`Bundle.ContMDiffRiemannianMetric.contMDiffWithinAt_inner` and its variants).
Mathlib states this for the metric of an `IsContMDiffRiemannianBundle` instance
(`ContMDiffWithinAt.inner_bundle`); here the metric is a term, so several metrics on the same
bundle can be compared.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  (g : ContMDiffRiemannianMetric IB n F E) {a b : ∀ y, E y} {s : Set B} {x : B}

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` within a set at a
point. -/
theorem contMDiffWithinAt_inner
    (ha : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) s x)
    (hb : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) s x) :
    ContMDiffWithinAt IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) s x :=
  (g.contMDiff x).contMDiffWithinAt.clm_bundle_apply₂_trivial ha hb

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` at a point. -/
theorem contMDiffAt_inner
    (ha : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) x)
    (hb : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) x) :
    ContMDiffAt IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) x :=
  g.contMDiffWithinAt_inner ha hb

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n` on a set. -/
theorem contMDiffOn_inner
    (ha : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)) s)
    (hb : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y)) s) :
    ContMDiffOn IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) s :=
  fun y hy ↦ g.contMDiffWithinAt_inner (ha y hy) (hb y hy)

/-- The inner product of two `C^n` sections for a `C^n` metric is `C^n`. -/
theorem contMDiff_inner
    (ha : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (a y)))
    (hb : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (b y))) :
    ContMDiff IB 𝓘(ℝ) n (fun y ↦ g.inner y (a y) (b y)) :=
  fun y ↦ g.contMDiffAt_inner (ha y) (hb y)

end Bundle.ContMDiffRiemannianMetric
