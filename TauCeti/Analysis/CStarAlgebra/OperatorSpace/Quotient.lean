/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Maps

/-!
# Quotients of operator spaces

For a closed subspace `V` of an operator space `E`, the quotient `E ⧸ V` is an operator space:
the norm of a matrix `x` over `E ⧸ V` is the infimum of the norms of the matrices over `E` that
lift `x`. In other words `M_{m,n}(E ⧸ V)` is the quotient of `M_{m,n}(E)` by `M_{m,n}(V)`.

## Main declarations

* `TauCeti.OperatorSpace.instQuotient`: the operator space structure on `E ⧸ V`.
* `TauCeti.OperatorSpace.isCompleteQuotient_mkQ`: the quotient map is a complete quotient map,
  sending the open unit ball of `M_{m,n}(E)` onto that of `M_{m,n}(E ⧸ V)` at every level; in
  particular it is a complete contraction (`TauCeti.OperatorSpace.isCompleteContraction_mkQ`).
* `TauCeti.OperatorSpace.isCompleteContraction_liftQ`: a complete contraction that vanishes on `V`
  descends to a complete contraction on `E ⧸ V`.

## References

* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §2.4.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 3.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]
  {V : Submodule ℂ E}

section Quotient

omit [OperatorSpace E] in
private instance nonempty_lift {m n : Type*} (x : Matrix m n (E ⧸ V)) :
    Nonempty {y : Matrix m n E // y.map V.mkQ = x} := by
  choose f hf using V.mkQ_surjective
  exact ⟨x.map f, by ext; simp [hf, -Submodule.mkQ_apply]⟩

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The infimum of the norms of the lifts to `E` of a matrix over `E ⧸ V`. -/
private noncomputable def liftNorm (x : Matrix m n (E ⧸ V)) : ℝ :=
  ⨅ y : {y : Matrix m n E // y.map V.mkQ = x}, matrixNorm y.val

private theorem bddBelow_lift (x : Matrix m n (E ⧸ V)) :
    BddBelow (Set.range fun y : {y : Matrix m n E // y.map V.mkQ = x} ↦ matrixNorm y.val) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact matrixNorm_nonneg _⟩

private theorem liftNorm_nonneg (x : Matrix m n (E ⧸ V)) : 0 ≤ liftNorm x :=
  Real.iInf_nonneg fun _ ↦ matrixNorm_nonneg _

private theorem liftNorm_map_le (y : Matrix m n E) : liftNorm (y.map V.mkQ) ≤ matrixNorm y :=
  ciInf_le (bddBelow_lift _) ⟨y, rfl⟩

private theorem exists_lift_lt {x : Matrix m n (E ⧸ V)} {c : ℝ} (h : liftNorm x < c) :
    ∃ y : Matrix m n E, y.map V.mkQ = x ∧ matrixNorm y < c := by
  obtain ⟨⟨y, hy⟩, hlt⟩ := exists_lt_of_ciInf_lt h
  exact ⟨y, hy, hlt⟩

private theorem liftNorm_submatrix_equiv_le (x : Matrix m n (E ⧸ V)) (e : p ≃ m) (f : q ≃ n) :
    liftNorm (x.submatrix e f) ≤ liftNorm x := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨y, rfl, hy⟩ := exists_lift_lt hc
  exact (liftNorm_map_le (y.submatrix e f)).trans_lt (by simpa using hy)

private theorem liftNorm_submatrix_equiv (x : Matrix m n (E ⧸ V)) (e : p ≃ m) (f : q ≃ n) :
    liftNorm (x.submatrix e f) = liftNorm x :=
  (liftNorm_submatrix_equiv_le x e f).antisymm <| by
    simpa using liftNorm_submatrix_equiv_le (x.submatrix e f) e.symm f.symm

private theorem liftNorm_scalarMulMul_le (α : Matrix p m ℂ) (x : Matrix m n (E ⧸ V))
    (β : Matrix n q ℂ) :
    liftNorm (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * liftNorm x * ‖ofMatrix β‖ := by
  have h : ‖ofMatrix α‖ * liftNorm x * ‖ofMatrix β‖ =
      ⨅ y : {y : Matrix m n E // y.map V.mkQ = x},
        ‖ofMatrix α‖ * matrixNorm y.val * ‖ofMatrix β‖ := by
    rw [liftNorm, Real.mul_iInf_of_nonneg (norm_nonneg _), Real.iInf_mul_of_nonneg (norm_nonneg _)]
  rw [h]
  refine le_ciInf ?_
  rintro ⟨y, rfl⟩
  rw [← map_scalarMulMul]
  exact (liftNorm_map_le _).trans (matrixNorm_scalarMulMul_le _ _ _)

private theorem liftNorm_fromBlocks (x : Matrix m n (E ⧸ V)) (y : Matrix p q (E ⧸ V)) :
    liftNorm (fromBlocks x 0 0 y) = max (liftNorm x) (liftNorm y) := by
  refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (le_ciInf ?_)
  · obtain ⟨x', rfl, hx⟩ := exists_lift_lt ((le_max_left _ _).trans_lt hc)
    obtain ⟨y', rfl, hy⟩ := exists_lift_lt ((le_max_right _ _).trans_lt hc)
    have h : (fromBlocks x' 0 0 y').map V.mkQ = fromBlocks (x'.map V.mkQ) 0 0 (y'.map V.mkQ) := by
      rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
    rw [← h]
    exact (liftNorm_map_le _).trans_lt (by simpa using ⟨hx, hy⟩)
  · rintro ⟨z, hz⟩
    have hx : (z.submatrix Sum.inl Sum.inl).map V.mkQ = x := by
      rw [← submatrix_map, hz]
      ext
      simp
    have hy : (z.submatrix Sum.inr Sum.inr).map V.mkQ = y := by
      rw [← submatrix_map, hz]
      ext
      simp
    exact max_le
      ((congrArg liftNorm hx).ge.trans <| (liftNorm_map_le _).trans
        (matrixNorm_submatrix_le z Sum.inl_injective Sum.inl_injective))
      ((congrArg liftNorm hy).ge.trans <| (liftNorm_map_le _).trans
        (matrixNorm_submatrix_le z Sum.inr_injective Sum.inr_injective))

end Quotient

variable [IsClosed (V : Set E)]

/-- The quotient of an operator space by a closed subspace is an operator space, for the infimum
of the norms of the lifts of a matrix. -/
noncomputable instance instQuotient : OperatorSpace (E ⧸ V) where
  -- This is the body of the private `liftNorm`: the data of a public instance may only mention
  -- public declarations. So `finMatrixNorm` is `liftNorm` by definition, and the proof fields,
  -- whose proofs may use private lemmas, apply the lemmas about `liftNorm` through `by exact`.
  finMatrixNorm m n x :=
    ⨅ y : {y : Matrix (Fin m) (Fin n) E // y.map V.mkQ = x}, matrixNorm y.val
  finMatrixNorm_nonneg x := by exact liftNorm_nonneg x
  finMatrixNorm_one_one x := by
    refine le_antisymm (le_of_forall_gt fun c hc ↦ ?_) (le_ciInf ?_)
    · obtain ⟨a, ha, hac⟩ := QuotientAddGroup.norm_lt_iff.1 hc
      have h : (of fun _ _ ↦ a : Matrix (Fin 1) (Fin 1) E).map V.mkQ = x := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← ha]
        simp [Submodule.Quotient.quotientAddGroupMk_eq_mk]
      rw [← h]
      exact (liftNorm_map_le _).trans_lt (by simpa [matrixNorm_of_unique] using hac)
    · rintro ⟨y, rfl⟩
      rw [matrixNorm_of_unique]
      exact Submodule.Quotient.norm_mk_le V (y 0 0)
  finMatrixNorm_fromBlocks x y := by
    exact (liftNorm_submatrix_equiv _ _ _).trans (liftNorm_fromBlocks x y)
  finMatrixNorm_scalarMulMul_le α x β := by exact liftNorm_scalarMulMul_le α x β

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem matrixNorm_eq_liftNorm (x : Matrix m n (E ⧸ V)) : matrixNorm x = liftNorm x :=
  (matrixNorm_def x).trans (liftNorm_submatrix_equiv x _ _)

/-- The norm of a matrix over a quotient `E ⧸ V` of an operator space is the infimum of the norms
of its lifts to `E`. -/
theorem matrixNorm_quotient (x : Matrix m n (E ⧸ V)) :
    matrixNorm x = ⨅ y : {y : Matrix m n E // y.map V.mkQ = x}, matrixNorm y.val :=
  matrixNorm_eq_liftNorm x

/-- The quotient map of an operator space by a closed subspace is a complete contraction. -/
@[simp, grind .]
theorem isCompleteContraction_mkQ : V.mkQ.IsCompleteContraction :=
  LinearMap.isCompleteContraction_def.2 fun _ _ y ↦
    (matrixNorm_eq_liftNorm _).trans_le (liftNorm_map_le y)

/-- The quotient map of an operator space by a closed subspace is a complete quotient map: a
matrix over `E ⧸ V` of norm less than `1` lifts to a matrix over `E` of norm less than `1`, at
every matrix level. -/
@[simp, grind .]
theorem isCompleteQuotient_mkQ : V.mkQ.IsCompleteQuotient :=
  .of_isCompleteContraction_of_exists_map_eq isCompleteContraction_mkQ fun _ x h ↦
    exists_lift_lt (matrixNorm_eq_liftNorm x ▸ h)

/-- A complete contraction that vanishes on the closed subspace `V` of `E` descends to a complete
contraction on `E ⧸ V`. -/
theorem isCompleteContraction_liftQ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [OperatorSpace F] {u : E →ₗ[ℂ] F} (hu : u.IsCompleteContraction) (h : V ≤ LinearMap.ker u) :
    (V.liftQ u h).IsCompleteContraction := by
  refine LinearMap.isCompleteContraction_def.2 fun m n x ↦ ?_
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨y, rfl, hy⟩ := isCompleteQuotient_mkQ.exists_map_eq hc
  have hmap : (y.map V.mkQ).map (V.liftQ u h) = y.map u := by
    ext
    simp
  rw [hmap]
  exact (hu.matrixNorm_map_le y).trans_lt hy

end OperatorSpace

end TauCeti
