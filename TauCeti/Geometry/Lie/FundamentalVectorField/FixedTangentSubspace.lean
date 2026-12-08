/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace

/-!
# Fundamental vector fields in fixed tangent subspaces

Let a Lie group `G` act smoothly on a manifold `M`, and let `x` be fixed by a subgroup `S` of `G`.
The differentials at `x` of the elements `k` of `S` carry the fundamental vector field `ξ_M(x)` to
`(Ad_k ξ)_M(x)` (`TauCeti.mfderiv_smul_fundamentalVectorField`). So when `ξ` is fixed by the
adjoint action of `S` (for instance when `G` is commutative, where the adjoint action is trivial),
`ξ_M(x)` is fixed by all these differentials: it lies in the fixed tangent subspace of `S` at `x`.

## Main results

* `TauCeti.fundamentalVectorField_mem_fixedTangentSubspace`: if `ξ` is fixed by the adjoint
  action of a subgroup `S`, the fundamental vector field `ξ_M` at a point fixed by `S` is fixed by
  the differentials of `S`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Fundamental vector fields at fixed points of a subgroup.** For a smooth action of a Lie group
`G`, a point `x` fixed by a subgroup `S` and an element `ξ` of the Lie algebra fixed by the adjoint
action of `S`, the fundamental vector field `ξ_M` takes at `x` a value fixed by the differentials
at `x` of the elements of `S`. -/
theorem fundamentalVectorField_mem_fixedTangentSubspace (S : Subgroup G) {x : M}
    (hx : x ∈ MulAction.fixedPoints S M) {ξ : GroupLieAlgebra I G}
    (hξ : ∀ k ∈ S, Lie.adjointContinuousLinearMap (I := I) k ξ = ξ) :
    fundamentalVectorField I' ξ x ∈ fixedTangentSubspace I' S x := by
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  refine (mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).2 fun k ↦ ?_
  have hkx : (k : G) • x = x := hx k
  have := mfderiv_smul_fundamentalVectorField (I := I) (I' := I') (k : G) ξ x
  rwa [hξ k k.property, hkx] at this

end TauCeti
