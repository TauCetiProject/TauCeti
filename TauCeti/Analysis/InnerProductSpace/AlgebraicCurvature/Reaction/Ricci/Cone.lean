/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.ODE
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ThreeDimensional

/-!
# Reaction invariance of the Ricci cone in dimension three

The diagonal Ricci reaction formula gives nonnegative Ricci contraction for the reaction
of a tensor with nonnegative Ricci curvature. This puts the reaction in the positive
tangent cone and proves invariance under the reaction ODE. By the dimension-three cone
identity this also proves invariance of the 2-nonnegative curvature operator cone.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Module Set

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The cone of algebraic curvature tensors with nonnegative Ricci contraction is invariant under
the reaction ODE in dimension three. -/
theorem isReactionInvariant_nonnegRicciCone (hV : finrank ℝ V = 3) :
    IsReactionInvariant
      (Subtype.val '' (nonnegRicciCone V : Set (algebraicCurvatureSubmodule V))) := by
  let C := nonnegRicciCone V
  let S := algebraicCurvatureSubmodule V
  have hconv : Convex ℝ (Subtype.val '' (C : Set S)) := by
    simpa only [Submodule.coe_subtype] using C.convex.linear_image S.subtype
  have hclosed : IsClosed (Subtype.val '' (C : Set S)) :=
    isClosed_algebraicCurvatureSubmodule.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed
  refine (isReactionInvariant_iff_forall_mem_posTangentConeAt hconv hclosed).2 ?_
  rintro r ⟨s, hs, rfl⟩
  have hAlg := mem_algebraicCurvatureSubmodule.mp s.property
  let q : S := ⟨reactionTensor s.val, mem_algebraicCurvatureSubmodule.mpr hAlg.reactionTensor⟩
  have hq : q ∈ C := mem_nonnegRicciCone.mpr
    (hAlg.isBivectorSymmetric.ricci_reactionTensor_apply_self_nonneg_of_ricci_nonneg hV
      (mem_nonnegRicciCone.mp hs))
  have hadd : (s.val + reactionTensor s.val) ∈ Subtype.val '' (C : Set S) := by
    refine ⟨s + q, C.add_mem hs hq, ?_⟩
    simp only [Submodule.coe_add, q]
  exact mem_posTangentConeAt_of_segment_subset (hconv.segment_subset ⟨s, hs, rfl⟩ hadd)

/-- The cone of algebraic curvature tensors with 2-nonnegative curvature operator is invariant
under the reaction ODE in dimension three. -/
theorem isReactionInvariant_twoNonnegCurvatureOperatorCone (hV : finrank ℝ V = 3) :
    IsReactionInvariant
      (Subtype.val ''
        (twoNonnegCurvatureOperatorCone V : Set (algebraicCurvatureSubmodule V))) := by
  rw [twoNonnegCurvatureOperatorCone_eq_nonnegRicciCone hV]
  exact isReactionInvariant_nonnegRicciCone hV

end TauCeti.FourTensor
