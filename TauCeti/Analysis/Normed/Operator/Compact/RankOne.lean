/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Matrix.Units
public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
public import TauCeti.Analysis.Normed.Operator.Compact.Ideal
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Rank-one operators in the algebra of compact operators

For vectors `x` and `y` of an inner product space `H` over `𝕜 = ℝ` or `ℂ`, the rank-one operator
`z ↦ ⟪y, z⟫ x` is an element `TauCeti.compactRankOne 𝕜 x y` of the ideal `K(H)` of compact
operators. These elements multiply as `(x ⊗ y*) (u ⊗ v*) = ⟪y, u⟫ (x ⊗ v*)`
(`TauCeti.compactRankOne_mul_compactRankOne`). The operator `x ⊗ x*` depends continuously on `x`
(`TauCeti.continuous_compactRankOne_self`), and for a unit vector `x` its range is one-dimensional
(`TauCeti.finrank_range_compactRankOne_self`). The operators `bᵢ ⊗ bⱼ*` of a Hilbert basis `b` span
a dense subspace of `K(H)` (`HilbertBasis.dense_span_compactRankOne`): a closed subspace of
operators containing them contains every compact operator
(`HilbertBasis.mem_of_isCompactOperator_of_forall_rankOne_mem`).

For a complex Hilbert space `H`, the ideal `K(H)` is a C⋆-algebra, and the results about its star
are stated for such `H`. The star exchanges the two vectors (`TauCeti.star_compactRankOne`), and the
rank-one operators `vᵢ ⊗ vⱼ*` of an orthonormal family are a family of matrix units
(`Orthonormal.isStarMatrixUnits_compactRankOne`). The projections of rank one in `K(H)` are the
operators `x ⊗ x*` for the unit vectors `x` (`IsStarProjection.exists_eq_compactRankOne`,
`TauCeti.isStarProjection_compactRankOne_self`).
-/

public section

noncomputable section

open InnerProductSpace

namespace TauCeti

section RCLike

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The rank-one operator `z ↦ ⟪y, z⟫ x` as an element of the ideal of compact operators. -/
def compactRankOne (x y : H) : compactOperatorIdeal 𝕜 H :=
  ⟨rankOne 𝕜 x y, mem_compactOperatorIdeal.2 (isCompactOperator_rankOne x y)⟩

@[simp]
theorem coe_compactRankOne (x y : H) :
    (compactRankOne 𝕜 x y : H →L[𝕜] H) = rankOne 𝕜 x y :=
  (rfl)

/-- The rank-one operator `x ⊗ x*` depends continuously on `x` in norm. -/
theorem continuous_compactRankOne_self : Continuous fun x : H ↦ compactRankOne 𝕜 x x :=
  (continuous_id.rankOne continuous_id).subtype_mk _

variable {𝕜} in
/-- The rank-one operator `x ⊗ x*` vanishes only for `x = 0`. -/
@[simp]
theorem compactRankOne_self_eq_zero_iff {x : H} : compactRankOne 𝕜 x x = 0 ↔ x = 0 := by
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_compactRankOne, rankOne_eq_zero, or_self]

/-- The rank-one operator `x ⊗ x*` of a unit vector has one-dimensional range. -/
theorem finrank_range_compactRankOne_self {x : H} (hx : ‖x‖ = 1) :
    Module.finrank 𝕜 (compactRankOne 𝕜 x x : H →L[𝕜] H).range = 1 :=
  (ContinuousLinearMap.isSymmetricProjection_and_finrank_range_eq_one_iff.2
    ⟨x, hx, coe_compactRankOne 𝕜 x x⟩).2

variable {𝕜} in
/-- The product of two rank-one operators is a multiple of a rank-one operator. -/
@[simp]
theorem compactRankOne_mul_compactRankOne (x y u v : H) :
    compactRankOne 𝕜 x y * compactRankOne 𝕜 u v = inner 𝕜 y u • compactRankOne 𝕜 x v :=
  Subtype.ext (rankOne_comp_rankOne x y u v)

variable {𝕜} in
/-- The rank-one operators of a Hilbert basis span a dense subspace of the compact operators. -/
theorem _root_.HilbertBasis.dense_span_compactRankOne [CompleteSpace H] {κ : Type*}
    (b : HilbertBasis κ 𝕜 H) :
    Dense (Submodule.span 𝕜 (Set.range (Function.uncurry fun i j ↦
      compactRankOne 𝕜 (b i) (b j))) : Set (compactOperatorIdeal 𝕜 H)) := by
  have : SMulMemClass (TwoSidedIdeal (H →L[𝕜] H)) 𝕜 (H →L[𝕜] H) :=
    .ofIsScalarTower _ 𝕜 (H →L[𝕜] H) _
  let c : compactOperatorIdeal 𝕜 H →ₗ[𝕜] H →L[𝕜] H :=
    SMulMemClass.subtype (compactOperatorIdeal 𝕜 H)
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun T ↦ ?_
  have hT := b.mem_of_isCompactOperator_of_forall_rankOne_mem
    (Submodule.isClosed_topologicalClosure ((Submodule.span 𝕜 (Set.range (Function.uncurry fun i j ↦
      compactRankOne 𝕜 (b i) (b j)))).map c))
    (fun i j ↦ Submodule.le_topologicalClosure _ <| by
      rw [← coe_compactRankOne]
      exact Submodule.mem_map_of_mem (f := c) (Submodule.subset_span (Set.mem_range_self (i, j))))
    (mem_compactOperatorIdeal.1 T.property)
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe] at hT

end RCLike

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of the rank-one operator `x ⊗ y*` is `y ⊗ x*`. -/
@[simp]
theorem star_compactRankOne (x y : H) : star (compactRankOne ℂ x y) = compactRankOne ℂ y x :=
  Subtype.ext <| by simp [ContinuousLinearMap.star_eq_adjoint]

/-- The rank-one operators of an orthonormal family are a family of matrix units. -/
theorem _root_.Orthonormal.isStarMatrixUnits_compactRankOne {κ : Type*} {v : κ → H}
    (hv : Orthonormal ℂ v) : IsStarMatrixUnits fun i j ↦ compactRankOne ℂ (v i) (v j) where
  mul_same i j k := by simp [hv.1 j]
  mul_of_ne i j k l h := by simp [hv.2 h]
  star_eq i j := star_compactRankOne _ _

/-- Rank-one projections in the algebra of compact operators are the operators `x ⊗ x*` for unit
vectors `x`. -/
theorem _root_.IsStarProjection.exists_eq_compactRankOne {p : compactOperatorIdeal ℂ H}
    (hp : IsStarProjection p) (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1) :
    ∃ x : H, ‖x‖ = 1 ∧ p = compactRankOne ℂ x x := by
  have hp' : IsStarProjection (p : H →L[ℂ] H) :=
    TwoSidedIdeal.starAlgHom_apply _ p ▸ hp.map (compactOperatorIdeal ℂ H).starAlgHom
  obtain ⟨x, hx, h⟩ :=
    ContinuousLinearMap.isStarProjection_and_finrank_range_eq_one_iff.1 ⟨hp', h1⟩
  exact ⟨x, hx, Subtype.ext h⟩

/-- Every unit vector defines a projection `x ⊗ x*` in the algebra of compact operators. -/
theorem isStarProjection_compactRankOne_self {x : H} (hx : ‖x‖ = 1) :
    IsStarProjection (compactRankOne ℂ x x) :=
  (Orthonormal.isStarMatrixUnits_compactRankOne (v := fun _ : Unit ↦ x)
    (orthonormal_subsingleton_iff.2 fun _ ↦ hx)).isStarProjection ()

/-- The sum of the rank-one projections of two orthogonal unit vectors is a projection. -/
theorem isStarProjection_compactRankOne_self_add {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    IsStarProjection (compactRankOne ℂ x x + compactRankOne ℂ y y) :=
  (isStarProjection_compactRankOne_self hx).add (isStarProjection_compactRankOne_self hy)
    (by simp [hxy])

end TauCeti
