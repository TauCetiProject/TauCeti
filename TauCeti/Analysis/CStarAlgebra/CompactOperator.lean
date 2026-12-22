/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.Hereditary.Ideal
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Operator.Compact.Ideal

/-!
# Strictly positive compact operators

On a complex Hilbert space `H`, the compact operators `K(H) = ↥(TauCeti.compactOperatorIdeal ℂ H)`
form a nonunital C⋆-algebra, ordered by the Loewner order of `H →L[ℂ] H`. A positive compact
operator `h` is strictly positive in `K(H)` (`closure (h * K(H) * h) = K(H)`, see
`TauCeti.CStarAlgebra.IsStrictlyPositive`) exactly when its range is dense in `H`
(`TauCeti.CStarAlgebra.isStrictlyPositive_compactOperator_iff_denseRange`).

If the range of `h` is dense, the closure of `h * K(H) * h` contains the rank-one operators
`h * rankOne ℂ w w' * h = rankOne ℂ (h w) (h w')`, hence by density every rank-one operator, and
hence every compact operator by the norm-convergent singular value expansion
(`TauCeti.mem_of_isCompactOperator_of_forall_rankOne_mem`). Conversely, a vector `v` orthogonal
to the range of `h` satisfies `⟪v, x v⟫ = 0` for every `x` in the closure of `h * K(H) * h`, and
`x = rankOne ℂ v v` gives `‖v‖ ^ 4 = 0`.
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
  have hadj : ContinuousLinearMap.adjoint (h : H →L[ℂ] H) = h :=
    congrArg Subtype.val hh.isSelfAdjoint.star_eq
  rw [isStrictlyPositive_def, and_iff_right hh]
  constructor
  · intro hdense
    rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
      Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    have hzero (x : compactOperatorIdeal ℂ H) : ⟪v, (x : H →L[ℂ] H) v⟫_ℂ = 0 := by
      refine closure_minimal (t := {x : compactOperatorIdeal ℂ H | ⟪v, (x : H →L[ℂ] H) v⟫_ℂ = 0})
        ?_ (isClosed_eq (by fun_prop) continuous_const) (hdense ▸ Set.mem_univ x)
      rintro _ ⟨y, rfl⟩
      exact (Submodule.mem_orthogonal' _ _).mp hv _ (LinearMap.mem_range_self _ _)
    simpa [inner_smul_right] using
      hzero ⟨rankOne ℂ v v, mem_compactOperatorIdeal.mpr (isCompactOperator_rankOne v v)⟩
  · intro hd
    -- The closure of `h * K(H) * h`, as an additive subgroup of `H →L[ℂ] H`.
    let L : compactOperatorIdeal ℂ H →+ compactOperatorIdeal ℂ H :=
      (AddMonoidHom.mulRight h).comp (AddMonoidHom.mulLeft h)
    let S : AddSubgroup (H →L[ℂ] H) :=
      L.range.topologicalClosure.map (compactOperatorIdeal ℂ H).coeAddMonoidHom
    have hS : (S : Set (H →L[ℂ] H)) =
        Subtype.val '' closure (Set.range fun x : compactOperatorIdeal ℂ H => h * x * h) := by
      simp [S, L, Function.comp_def, mul_assoc]
    have hS_closed : IsClosed (S : Set (H →L[ℂ] H)) := by
      rw [hS]
      exact isClosed_compactOperatorIdeal.isClosedMap_subtypeVal _ isClosed_closure
    have hrank (u v : H) : rankOne ℂ u v ∈ S := by
      refine hd.induction_on₂ (p := fun u v => rankOne ℂ u v ∈ S)
        (hS_closed.preimage (f := fun q : H × H => rankOne ℂ q.1 q.2) (by fun_prop))
        (fun w w' => ?_) u v
      rw [← SetLike.mem_coe, hS]
      refine ⟨h * ⟨rankOne ℂ w w', mem_compactOperatorIdeal.mpr (isCompactOperator_rankOne w w')⟩
        * h, subset_closure ⟨_, rfl⟩, ?_⟩
      simp [ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp, hadj]
    refine Set.eq_univ_of_forall fun x => ?_
    have hx := mem_of_isCompactOperator_of_forall_rankOne_mem hS_closed hrank
      (mem_compactOperatorIdeal.mp x.property)
    rw [← SetLike.mem_coe, hS] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy

end TauCeti.CStarAlgebra
