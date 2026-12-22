/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Family
public import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
public import TauCeti.Analysis.InnerProductSpace.RankOne
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
public import TauCeti.Analysis.Normed.Operator.Compact.Ideal
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Topology.Algebra.Module.Span

/-!
# Rank-one operators in the algebra of compact operators

For a complex Hilbert space `H`, the rank-one operator `z ↦ ⟪y, z⟫ x` is an element
`TauCeti.compactRankOne x y` of the C⋆-algebra `K(H)` of compact operators. These elements multiply
as `(x ⊗ y*) (u ⊗ v*) = ⟪y, u⟫ (x ⊗ v*)` (`TauCeti.compactRankOne_mul_compactRankOne`), and the star
exchanges the two vectors (`TauCeti.star_compactRankOne`).

The rank-one operators `bᵢ ⊗ bⱼ*` of an orthonormal family are a family of matrix units
(`Orthonormal.isMatrixUnitFamily_compactRankOne`), and for a Hilbert basis their linear span is
dense in `K(H)` (`HilbertBasis.dense_span_compactRankOne`): a closed subspace of operators
containing them contains every compact operator
(`TauCeti.mem_of_isCompactOperator_of_forall_rankOne_basis_mem`). The projections of rank one in
`K(H)` are the operators `x ⊗ x*` for the unit vectors `x` (`TauCeti.exists_eq_compactRankOne`,
`TauCeti.isStarProjection_compactRankOne`, `TauCeti.finrank_range_compactRankOne`), and `x ⊗ x*`
depends continuously on `x` (`TauCeti.continuous_compactRankOne_self`).
-/

public section

noncomputable section

open InnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The rank-one operator `z ↦ ⟪y, z⟫ x` as an element of the ideal of compact operators. -/
def compactRankOne (x y : H) : compactOperatorIdeal ℂ H :=
  ⟨rankOne ℂ x y, mem_compactOperatorIdeal.2 (isCompactOperator_rankOne x y)⟩

@[simp]
theorem coe_compactRankOne (x y : H) :
    (compactRankOne x y : H →L[ℂ] H) = rankOne ℂ x y :=
  (rfl)

/-- The rank-one operator `x ⊗ x*` depends continuously on `x` in norm. -/
theorem continuous_compactRankOne_self : Continuous fun x : H ↦ compactRankOne x x :=
  (continuous_id.rankOne continuous_id).subtype_mk _

variable [CompleteSpace H]

/-- The product of two rank-one operators is a multiple of a rank-one operator. -/
@[simp]
theorem compactRankOne_mul_compactRankOne (x y u v : H) :
    compactRankOne x y * compactRankOne u v = inner ℂ y u • compactRankOne x v :=
  Subtype.ext (rankOne_comp_rankOne x y u v)

/-- The adjoint of the rank-one operator `x ⊗ y*` is `y ⊗ x*`. -/
@[simp]
theorem star_compactRankOne (x y : H) : star (compactRankOne x y) = compactRankOne y x :=
  Subtype.ext <| by simp [ContinuousLinearMap.star_eq_adjoint]

/-- The rank-one operators of an orthonormal family are a family of matrix units. -/
theorem _root_.Orthonormal.isMatrixUnitFamily_compactRankOne {κ : Type*} {v : κ → H}
    (hv : Orthonormal ℂ v) : IsMatrixUnitFamily fun i j ↦ compactRankOne (v i) (v j) where
  mul_same i j k := by simp [hv.1 j]
  mul_of_ne i j k l h := by simp [hv.2 h]
  star_eq i j := star_compactRankOne _ _

/-- A closed subspace of operators containing the rank-one operators `bᵢ ⊗ bⱼ*` of a Hilbert basis
contains every compact operator. -/
theorem mem_of_isCompactOperator_of_forall_rankOne_basis_mem {𝕜 E κ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (b : HilbertBasis κ 𝕜 E)
    {L : Submodule 𝕜 (E →L[𝕜] E)} (hL : IsClosed (L : Set (E →L[𝕜] E)))
    (h : ∀ i j, rankOne 𝕜 (b i) (b j) ∈ L) {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    T ∈ L := by
  have hb := Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  have h₂ (i : κ) (v : E) : rankOne 𝕜 (b i) v ∈ L :=
    (rankOne 𝕜 (b i)).continuous.apply_mem_of_dense_span hb hL (Set.forall_mem_range.2 (h i)) v
  have h₃ (u v : E) : rankOne 𝕜 u v ∈ L := by
    simpa using ((rankOne 𝕜 (E := E) (F := E)).flip v).continuous.apply_mem_of_dense_span hb hL
      (Set.forall_mem_range.2 fun i ↦ by simpa using h₂ i v) u
  exact mem_of_isCompactOperator_of_forall_rankOne_mem (s := L) hL h₃ hT

/-- The rank-one operators of a Hilbert basis span a dense subspace of the compact operators. -/
theorem _root_.HilbertBasis.dense_span_compactRankOne {κ : Type*} (b : HilbertBasis κ ℂ H) :
    Dense (Submodule.span ℂ (Set.range (Function.uncurry fun i j ↦
      compactRankOne (b i) (b j))) : Set (compactOperatorIdeal ℂ H)) := by
  let c : compactOperatorIdeal ℂ H →ₗ[ℂ] H →L[ℂ] H := .ofClass (compactOperatorIdeal ℂ H).starAlgHom
  have hc : ⇑c = Subtype.val := funext fun T ↦ by
    rw [LinearMap.coe_ofClass, TwoSidedIdeal.starAlgHom_apply]
  refine Topology.IsInducing.subtypeVal.dense_iff.2 fun T ↦ ?_
  have hT := mem_of_isCompactOperator_of_forall_rankOne_basis_mem b
    (Submodule.isClosed_topologicalClosure ((Submodule.span ℂ (Set.range (Function.uncurry fun i j ↦
      compactRankOne (b i) (b j)))).map c))
    (fun i j ↦ Submodule.le_topologicalClosure _ <| by
      rw [← coe_compactRankOne, ← hc]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self (i, j))))
    (mem_compactOperatorIdeal.1 T.property)
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe, hc] at hT

/-- Rank-one projections in the algebra of compact operators are the operators `x ⊗ x*` for unit
vectors `x`. -/
theorem exists_eq_compactRankOne {p : compactOperatorIdeal ℂ H} (hp : IsStarProjection p)
    (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1) :
    ∃ x : H, ‖x‖ = 1 ∧ p = compactRankOne x x := by
  have hp' : IsStarProjection (p : H →L[ℂ] H) :=
    TwoSidedIdeal.starAlgHom_apply _ p ▸ hp.map (compactOperatorIdeal ℂ H).starAlgHom
  obtain ⟨x, hx, h⟩ :=
    ContinuousLinearMap.isStarProjection_and_finrank_range_eq_one_iff.1 ⟨hp', h1⟩
  exact ⟨x, hx, Subtype.ext h⟩

/-- Every unit vector defines a projection `x ⊗ x*` in the algebra of compact operators. -/
theorem isStarProjection_compactRankOne {x : H} (hx : ‖x‖ = 1) :
    IsStarProjection (compactRankOne x x) :=
  (Orthonormal.isMatrixUnitFamily_compactRankOne (v := fun _ : Unit ↦ x)
    (orthonormal_subsingleton_iff.2 fun _ ↦ hx)).isStarProjection ()

/-- The sum of the rank-one projections of two orthogonal unit vectors is a projection. -/
theorem isStarProjection_compactRankOne_add {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = 0) :
    IsStarProjection (compactRankOne x x + compactRankOne y y) :=
  (isStarProjection_compactRankOne hx).add (isStarProjection_compactRankOne hy) (by simp [hxy])

/-- The rank-one operators of a unit vector have one-dimensional range. -/
theorem finrank_range_compactRankOne {x : H} (hx : ‖x‖ = 1) :
    Module.finrank ℂ (compactRankOne x x : H →L[ℂ] H).range = 1 :=
  (ContinuousLinearMap.isStarProjection_and_finrank_range_eq_one_iff.2 ⟨x, hx, rfl⟩).2

omit [CompleteSpace H] in
/-- The rank-one operator `x ⊗ x*` vanishes only for `x = 0`. -/
@[simp]
theorem compactRankOne_self_eq_zero_iff {x : H} : compactRankOne x x = 0 ↔ x = 0 := by
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_compactRankOne, rankOne_eq_zero, or_self]

end TauCeti
