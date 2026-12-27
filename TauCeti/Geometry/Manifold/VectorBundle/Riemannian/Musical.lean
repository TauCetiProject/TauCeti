/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The musical isomorphism of a fibre metric

A `C^n` fibre metric `g` on a vector bundle `V` of finite rank identifies each fibre with its dual,
`v ↦ g(v, ·)` (`Bundle.ContMDiffRiemannianMetric.isInvertible_inner`). In particular a vector of a
fibre is determined by its inner products (`Bundle.ContMDiffRiemannianMetric.ext_inner_right`). The
metric is data, so this applies to bundles whose fibres carry another norm.
-/

public section

open Bundle
open scoped ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (g : ContMDiffRiemannianMetric I n F V)

/-- A fibre metric of a bundle of finite rank identifies each fibre with its dual, `v ↦ g(v, ·)`. -/
theorem isInvertible_inner (x : M) : (g.inner x).IsInvertible := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := VectorBundle.isTopologicalAddGroup ℝ F V x
  have := VectorBundle.continuousSMul ℝ F V x
  exact ContinuousLinearMap.isInvertible_of_pos (g.pos x)

/-- A vector of a fibre is determined by its inner products. -/
theorem ext_inner_right {x : M} {v w : V x} (h : ∀ u, g.inner x v u = g.inner x w u) : v = w :=
  (g.isInvertible_inner x).injective (ContinuousLinearMap.ext h)

end Bundle.ContMDiffRiemannianMetric
