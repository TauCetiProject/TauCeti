/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear

/-!
# The exponential flow of a linear action

Let a real Lie group `G` act smoothly and linearly on a normed space `V`, and let `ξ_V`
(`TauCeti.fundamentalLinearMap`) be the linear map by which an element `ξ` of its Lie algebra acts
on `V`. The curve `t ↦ exp (t ξ) • v` solves the linear differential equation `x' = ξ_V x`
(`TauCeti.hasDerivAt_mulInvariantExp_smul_smul`). This is the case of a linear action in
`TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul`, which says that on a manifold this curve is an
integral curve of the fundamental vector field, read as a derivative in the vector space `V`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) 1 G V]

/-- **The exponential flow of a linear action.** The curve `t ↦ exp (t ξ) • v` solves the linear
differential equation `x' = ξ_V x`. -/
theorem hasDerivAt_mulInvariantExp_smul_smul (ξ : GroupLieAlgebra I G) (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mulInvariantExp (I := I) (s • ξ) • v)
      (fundamentalLinearMap I G V ξ (mulInvariantExp (I := I) (t • ξ) • v)) t := by
  have h := isMIntegralCurve_mulInvariantExp_smul_smul (I := I) (I' := 𝓘(ℝ, V)) ξ v t
  refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv ?_)
  exact congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ))
    (fundamentalLinearMap_apply_eq_fundamentalVectorField (I := I) (V := V) ξ _).symm

end TauCeti
