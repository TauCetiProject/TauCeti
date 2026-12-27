/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
public import TauCeti.Analysis.Normed.Operator.Compact.Ideal

/-!
# Strictly positive compact operators

On a complex Hilbert space `H`, the compact operators `K(H) = ↥(TauCeti.compactOperatorIdeal ℂ H)`
form a nonunital C⋆-algebra, ordered by the Loewner order of `H →L[ℂ] H`. A positive compact
operator `h` is strictly positive in `K(H)` (`closure (h * K(H) * h) = K(H)`, see
`TauCeti.CStarAlgebra.IsStrictlyPositive`) exactly when its range is dense in `H`
(`TauCeti.CStarAlgebra.isStrictlyPositive_compactOperator_iff_denseRange`).

The inclusion of `K(H)` in `H →L[ℂ] H` is a nondegenerate representation, since a vector `v` killed
by every compact operator is killed by `rankOne ℂ v v`; so a strictly positive compact operator has
dense range (`TauCeti.CStarAlgebra.IsStrictlyPositive.dense_range_of_isNondegenerate`).
Conversely, if the range of `h` is dense, the image in `H →L[ℂ] H` of the hereditary
C⋆-subalgebra `closure (h * K(H) * h)` contains the rank-one operators
`h * rankOne ℂ w w' * h = rankOne ℂ (h w) (h w')`, hence by density every rank-one operator, and
hence every compact operator by the norm-convergent singular value expansion
(`TauCeti.mem_of_isCompactOperator_of_forall_rankOne_mem`).
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace TauCeti.CStarAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive compact operator `h` is strictly positive in the C⋆-algebra `K(H)` of compact
operators exactly when its range is dense in `H`. -/
theorem isStrictlyPositive_compactOperator_iff_denseRange {h : compactOperatorIdeal ℂ H}
    (hh : 0 ≤ h) :
    CStarAlgebra.IsStrictlyPositive h ↔ DenseRange (h : H →L[ℂ] H) := by
  refine ⟨fun hsp => ?_, fun hd => ?_⟩
  · have hπ : (compactOperatorIdeal ℂ H).starAlgHom.IsNondegenerate :=
      NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero.mpr fun v hv => by
        simpa using hv ⟨rankOne ℂ v v, mem_compactOperatorIdeal.mpr (isCompactOperator_rankOne v v)⟩
    rw [DenseRange]
    simpa using hsp.dense_range_of_isNondegenerate _ hπ
  have hadj : ContinuousLinearMap.adjoint (h : H →L[ℂ] H) = h := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← TwoSidedIdeal.coe_star, hh.isSelfAdjoint.star_eq]
  -- The image in `H →L[ℂ] H` of the hereditary C⋆-subalgebra `closure (h * K(H) * h)`.
  let S := (hereditarySubalgebra h hh.isSelfAdjoint).map (compactOperatorIdeal ℂ H).starAlgHom
  have hS_closed : IsClosed (S : Set (H →L[ℂ] H)) := by
    rw [NonUnitalStarSubalgebra.coe_map, TwoSidedIdeal.coe_starAlgHom]
    exact isClosed_compactOperatorIdeal.isClosedMap_subtypeVal _
      (isClosed_hereditarySubalgebra h hh.isSelfAdjoint)
  have hrank (u v : H) : rankOne ℂ u v ∈ S := by
    refine hd.induction_on₂ (p := fun u v => rankOne ℂ u v ∈ S)
      (hS_closed.preimage (f := fun q : H × H => rankOne ℂ q.1 q.2) (by fun_prop))
      (fun w w' => NonUnitalStarSubalgebra.mem_map.mpr ⟨h * ⟨rankOne ℂ w w',
        mem_compactOperatorIdeal.mpr (isCompactOperator_rankOne w w')⟩ * h,
        mul_self_mem_hereditarySubalgebra _ _ _, ?_⟩) u v
    simp [ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp, hadj]
  rw [isStrictlyPositive_iff_hereditarySubalgebra_eq_top hh, eq_top_iff]
  intro x _
  have hx := mem_of_isCompactOperator_of_forall_rankOne_mem hS_closed hrank
    (mem_compactOperatorIdeal.mp x.property)
  rw [← SetLike.mem_coe, NonUnitalStarSubalgebra.coe_map] at hx
  exact (compactOperatorIdeal ℂ H).starAlgHom_injective.mem_set_image.mp
    (by rwa [TwoSidedIdeal.starAlgHom_apply])

end TauCeti.CStarAlgebra
