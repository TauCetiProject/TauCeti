/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sharp

/-!
# Reaction invariance of the cone of nonnegative curvature operators

Hamilton's theorem that nonnegative curvature operator is preserved by the Ricci flow rests, by
his maximum principle for systems, on the corresponding statement for the reaction ODE
`R' = Q(R)` on algebraic curvature tensors. On the operator side `Q(R) = 2 (R² + R#)`, and both
summands are nonnegative when `R` is: `R²` because `R` is symmetric, and the sharp product `R#` by
its expression in an eigenbasis of `R`
(`TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg_of_nonneg`).
So `Q` maps the cone of nonnegative curvature operators into itself, which puts `Q(r)` in the
positive tangent cone at every point `r` of the cone, in every dimension.

## Main results

* `TauCeti.FourTensor.isReactionInvariant_nonnegCurvatureOperatorCone`: the cone of algebraic
  curvature tensors with nonnegative curvature operator is invariant under `R' = Q(R)`.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
-/

public section

open Module Set

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Hamilton's invariance of nonnegative curvature operator.** The cone of algebraic curvature
tensors with nonnegative curvature operator is invariant under the reaction ODE `R' = Q(R)`, in
every dimension. -/
theorem isReactionInvariant_nonnegCurvatureOperatorCone :
    IsReactionInvariant
      (Subtype.val '' (nonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) := by
  let C := nonnegCurvatureOperatorCone V
  let S := algebraicCurvatureSubmodule V
  have hconv : Convex ℝ (Subtype.val '' (C : Set S)) := by
    simpa only [Submodule.coe_subtype] using C.convex.linear_image S.subtype
  have hclosed : IsClosed (Subtype.val '' (C : Set S)) :=
    isClosed_algebraicCurvatureSubmodule.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed
  refine (isReactionInvariant_iff_forall_mem_posTangentConeAt hconv hclosed).2 ?_
  rintro r ⟨s, hs, rfl⟩
  have hAlg := mem_algebraicCurvatureSubmodule.mp s.property
  let q : S := ⟨reactionTensor s.val, mem_algebraicCurvatureSubmodule.mpr hAlg.reactionTensor⟩
  have hq : q ∈ C := mem_nonnegCurvatureOperatorCone.mpr
    (hAlg.isBivectorSymmetric.inner_curvatureEndomorphism_reactionTensor_nonneg_of_nonneg
      (mem_nonnegCurvatureOperatorCone.mp hs))
  have hadd : (s.val + reactionTensor s.val) ∈ Subtype.val '' (C : Set S) := by
    refine ⟨s + q, C.add_mem hs hq, ?_⟩
    simp only [Submodule.coe_add, q]
  exact mem_posTangentConeAt_of_segment_subset (hconv.segment_subset ⟨s, hs, rfl⟩ hadd)

end TauCeti.FourTensor
