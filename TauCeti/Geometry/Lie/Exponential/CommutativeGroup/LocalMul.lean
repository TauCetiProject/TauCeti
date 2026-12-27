/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.BCH.ModelSpace
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic

/-!
# The local group law of a commutative Lie group

For a commutative Lie group the exponential is a homomorphism
(`GroupLieAlgebra.mulInvariantExp_add`), so the local group law `x ∗ y = log (exp x * exp y)` on
the model space (`TauCeti.mulInvariantLocalMul`) is addition near the origin.

## Main results

* `TauCeti.eventually_mulInvariantLocalMul_eq_add`: for a commutative group the local group law is
  addition near the origin.
-/

public section

open Filter
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-- For a commutative group the local group law is addition near the origin: `x ∗ y = x + y`,
since the exponential is then a homomorphism and the logarithm inverts it near the origin. -/
theorem eventually_mulInvariantLocalMul_eq_add [IsMulCommutative G] :
    ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), mulInvariantLocalMul I G p = p.1 + p.2 := by
  have hadd : Tendsto (fun p : E × E ↦ p.1 + p.2) (𝓝 ((0 : E), (0 : E))) (𝓝 0) := by
    simpa using (continuous_add (M := E)).tendsto ((0 : E), (0 : E))
  filter_upwards [hadd.eventually (eventually_mulInvariantLog_exp (I := I) (G := G))] with p hp
  have hexp : mulInvariantExp (I := I) (G := G) p.1 * mulInvariantExp (I := I) (G := G) p.2 =
      mulInvariantExp (I := I) (G := G) (p.1 + p.2) :=
    (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) p.1 p.2).symm
  rw [mulInvariantLocalMul_def, hexp]
  exact hp

end TauCeti
