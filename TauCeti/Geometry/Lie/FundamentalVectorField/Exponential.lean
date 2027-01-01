/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# The exponential flow preserves its generator

Let a Lie group `G` act on a manifold `M`, and let `ξ` be in the Lie algebra of `G`. The flow of the
fundamental vector field `ξ_M` is `x ↦ exp(t ξ) • x`. Translation by `g` carries `ξ_M` to
`(Ad_g ξ)_M`, and `exp(t ξ)` fixes `ξ` under the adjoint action, so the differential of the flow
carries `ξ_M` to itself.

## Main results

* `TauCeti.mfderiv_mulInvariantExp_smul_smul_fundamentalVectorField`: the differential of
  `x ↦ exp(t ξ) • x` sends `ξ_M(x)` to `ξ_M(exp(t ξ) • x)`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I I' 1 G M]

/-- **The exponential flow preserves its generator**: the differential of `x ↦ exp(t ξ) • x` sends
`ξ_M(x)` to `ξ_M(exp(t ξ) • x)`. -/
theorem mfderiv_mulInvariantExp_smul_smul_fundamentalVectorField (ξ : GroupLieAlgebra I G) (t : ℝ)
    (x : M) :
    mfderiv I' I' (fun y : M ↦ mulInvariantExp (I := I) (t • ξ) • y) x
        (fundamentalVectorField I' ξ x) =
      fundamentalVectorField I' ξ (mulInvariantExp (I := I) (t • ξ) • x) := by
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  rw [mfderiv_smul_fundamentalVectorField, ← Lie.tangentAd_apply,
    Lie.tangentAd_mulInvariantExp_smul_self]

end TauCeti
