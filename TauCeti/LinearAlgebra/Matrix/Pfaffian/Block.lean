/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Sum.Interval
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Data.Matrix.Block
import TauCeti.Order.Sum.Order

/-!
# Pfaffians of block matrices

The Pfaffian of a block matrix indexed by `α ⊕ₗ β`, in lexicographic block order (all of `α`
before all of `β`), in the two cases where it is computed from the blocks.

* `Matrix.pfaffian_fromBlocks_zero₁₂`: when the upper-right block vanishes, the Pfaffian is
  `pfaffian A * pfaffian D`, the product of the Pfaffians of the diagonal blocks. The Pfaffian
  reads only the entries above the diagonal, so the lower-left block is arbitrary; for a skew
  matrix it vanishes too, and this is the Pfaffian of the block-diagonal matrix `A ⊕ D`.
* `Matrix.pfaffian_fromBlocks_offDiagonal`: for an off-diagonal skew block matrix, the Pfaffian
  is `(-1) ^ (n * (n - 1) / 2) * det M`, where `M` is the upper-right block and
  `n = Fintype.card α` is its size.

The block restriction identity is `Matrix.fromBlocks_offDiagonal_submatrix_sumMap`.
The lexicographic deletion order isomorphism is `OrderIso.sumLexFinSuccAbove`.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, §2 for the Pfaffian of a
  block-diagonal matrix, and (16) for the Pfaffian of an off-diagonal block matrix.
-/

public section

open Finset

namespace Matrix

variable {α R : Type*} [Fintype α] [LinearOrder α] [CommRing R]

/-- Deleting the left indices `a` and `j` from a block matrix with zero upper-right block
leaves the block matrix of the same shape, whose upper-left block is `A` with rows and columns
`a` and `j` deleted. -/
private theorem pfaffian_fromBlocks_zero₁₂_submatrix_ne {β : Type*} [Fintype β] [LinearOrder β]
    (A : Matrix α α R) (C : Matrix β α R) (D : Matrix β β R) (a j : α) :
    (((fromBlocks A 0 C D).submatrix ofLex ofLex).submatrix
      (Subtype.val : {x : α ⊕ₗ β // x ≠ toLex (Sum.inl a) ∧ x ≠ toLex (Sum.inl j)} → α ⊕ₗ β)
      Subtype.val).pfaffian =
      ((fromBlocks (A.submatrix (Subtype.val : {x : α // x ≠ a ∧ x ≠ j} → α) Subtype.val) 0
        (C.submatrix id Subtype.val) D).submatrix ofLex ofLex).pfaffian := by
  -- The remaining indices are the left indices other than `a` and `j`, then all of `β`.
  let left : {x : α // x ≠ a ∧ x ≠ j} ≃o {c : α // toLex (Sum.inl c) ≠
      (toLex (Sum.inl a) : α ⊕ₗ β) ∧ toLex (Sum.inl c) ≠ (toLex (Sum.inl j) : α ⊕ₗ β)} :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp
      map_rel_iff' := Iff.rfl }
  let right : β ≃o {c : β // toLex (Sum.inr c) ≠ (toLex (Sum.inl a) : α ⊕ₗ β) ∧
      toLex (Sum.inr c) ≠ (toLex (Sum.inl j) : α ⊕ₗ β)} :=
    { toEquiv := (Equiv.subtypeUnivEquiv fun _ ↦ by simp).symm
      map_rel_iff' := Iff.rfl }
  let e := (left.sumLexCongr right).trans
    (OrderIso.subtypeSumLex (p := fun x ↦ x ≠ toLex (Sum.inl a) ∧ x ≠ toLex (Sum.inl j))).symm
  have he (x : {x : α // x ≠ a ∧ x ≠ j} ⊕ₗ β) :
      (e x).val = toLex (Sum.map Subtype.val id (ofLex x)) := by
    obtain ⟨c | c, rfl⟩ := toLex.surjective x <;>
      simp only [e, OrderIso.trans_apply, OrderIso.sumLexCongr_apply, ofLex_toLex, Sum.map_inl,
        Sum.map_inr, id_eq, OrderIso.subtypeSumLex_symm_apply_inl,
        OrderIso.subtypeSumLex_symm_apply_inr] <;>
      rw [← OrderIso.coe_toEquiv] <;>
      simp only [left, right, Equiv.subtypeEquivRight_apply_coe, Equiv.subtypeUnivEquiv_symm_apply]
  rw [← pfaffian_submatrix_orderIso _ e, submatrix_submatrix, submatrix_submatrix]
  refine congrArg pfaffian (Matrix.ext fun x y ↦ ?_)
  obtain ⟨x | x, rfl⟩ := toLex.surjective x <;> obtain ⟨y | y, rfl⟩ := toLex.surjective y <;>
    simp [he]

/-- The Pfaffian of a block matrix whose upper-right block is zero, in lexicographic block
order, is the product of the Pfaffians of its two diagonal blocks. The lower-left block `C` is
arbitrary, since the Pfaffian reads only the entries above the diagonal; taking `C = 0` gives
the Pfaffian of the block-diagonal matrix `A ⊕ D` (Haber, §2). -/
@[simp]
theorem pfaffian_fromBlocks_zero₁₂ {β : Type*} [Fintype β] [LinearOrder β]
    (A : Matrix α α R) (C : Matrix β α R) (D : Matrix β β R) :
    ((fromBlocks A 0 C D).submatrix ofLex ofLex).pfaffian = A.pfaffian * D.pfaffian := by
  -- Strong induction on the size of `α`, expanding both `A` and the block matrix along the row
  -- of the least index of `α`.
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases isEmpty_or_nonempty α with hα | hα
  · have he (i : β) : (OrderIso.emptySumLex (β := α)).symm i = toLex (Sum.inr i) := by
      rw [OrderIso.symm_apply_eq, OrderIso.emptySumLex_apply_inr]
    rw [pfaffian_of_isEmpty A, one_mul, ← pfaffian_submatrix_orderIso _ OrderIso.emptySumLex.symm]
    refine congrArg pfaffian (Matrix.ext fun i j ↦ ?_)
    simp [he]
  obtain ⟨a, ha⟩ : ∃ a : α, IsBot a :=
    ⟨univ.min' univ_nonempty, fun x ↦ min'_le _ _ (mem_univ x)⟩
  have hbot : IsBot (toLex (Sum.inl a) : α ⊕ₗ β) := by
    intro x
    obtain ⟨c | c, rfl⟩ := toLex.surjective x
    · exact Sum.Lex.inl_le_inl_iff.mpr (ha c)
    · exact Sum.Lex.inl_le_inr a c
  rw [pfaffian_eq_sum_mul_pfaffian_submatrix _ hbot, pfaffian_eq_sum_mul_pfaffian_submatrix A ha,
    Fintype.sum_sumLex_ne_inl, sum_mul]
  -- The partners of `toLex (Sum.inl a)` on the right contribute entries of the zero block.
  simp only [submatrix_apply, ofLex_toLex, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    Matrix.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
  have hcard : #{x : α ⊕ₗ β | toLex (Sum.inl a) < x ∧ x < toLex (Sum.inl j)} =
      #{x : α | a < x ∧ x < j} := by
    rw [← card_map ⟨fun x ↦ (toLex (Sum.inl x) : α ⊕ₗ β), toLex.injective.comp Sum.inl_injective⟩]
    congr 1
    ext x
    obtain ⟨c | c, rfl⟩ := toLex.surjective x <;> simp
  have hT : Fintype.card {x : α // x ≠ a ∧ x ≠ j} < n :=
    h ▸ Fintype.card_subtype_lt (p := fun x : α ↦ x ≠ a ∧ x ≠ j) fun hx ↦ hx.1 rfl
  rw [hcard, mul_assoc _ _ D.pfaffian]
  exact congrArg _ ((pfaffian_fromBlocks_zero₁₂_submatrix_ne A C D a j).trans (ih _ hT _ _ rfl))

/-- Expanding the Pfaffian along the first left row leaves only right partners, with the
same minors as in the determinant expansion and an extra factor of `(-1) ^ n`. -/
private theorem pfaffian_fromBlocks_offDiagonal_succ {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).pfaffian =
      ∑ j : Fin (n + 1), (-1) ^ (n + (j : ℕ)) * M 0 j *
        ((fromBlocks 0 (M.submatrix Fin.succ j.succAbove)
          (-(M.submatrix Fin.succ j.succAbove)ᵀ) 0).submatrix ofLex ofLex).pfaffian := by
  let A : Matrix (Fin (n + 1) ⊕ₗ Fin (n + 1)) (Fin (n + 1) ⊕ₗ Fin (n + 1)) R :=
    (fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex
  have hbot : IsBot (toLex (Sum.inl 0) : Fin (n + 1) ⊕ₗ Fin (n + 1)) := by
    rw [← (bot_eq_zero : (⊥ : Fin (n + 1)) = 0), Sum.Lex.inl_bot]
    exact isBot_bot
  rw [pfaffian_eq_sum_mul_pfaffian_submatrix A hbot]
  refine (Fintype.sum_sumLex_ne_inl (0 : Fin (n + 1)) _).trans ?_
  simp only [A, submatrix_apply, ofLex_toLex, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero,
    zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  let N := M.submatrix Fin.succ j.succAbove
  have hminor :
      (A.submatrix (Subtype.val :
        {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)} → _)
        Subtype.val).pfaffian =
      ((fromBlocks 0 N (-Nᵀ) 0).submatrix ofLex ofLex).pfaffian := by
    have hmap : (ofLex ∘ Subtype.val) ∘ OrderIso.sumLexFinSuccAbove (0 : Fin (n + 1)) j =
        Sum.map Fin.succ j.succAbove ∘ ofLex := by
      funext x
      simp only [Function.comp_apply, OrderIso.sumLexFinSuccAbove_apply, Fin.succAbove_zero,
        ofLex_toLex]
    rw [← pfaffian_submatrix_orderIso _ (OrderIso.sumLexFinSuccAbove (0 : Fin (n + 1)) j)]
    simp only [A, submatrix_submatrix]
    rw [hmap, fromBlocks_offDiagonal_submatrix_sumMap]
  have hcard : #{x : Fin (n + 1) ⊕ₗ Fin (n + 1) |
      toLex (Sum.inl 0) < x ∧ x < toLex (Sum.inr j)} = n + (j : ℕ) := by
    -- Split the interval into the left tail and the right initial segment, then count each.
    rw [filter_lt_lt_eq_Ioo, Sum.Lex.Ioo_inl_inr, card_map, card_disjSum,
      Fin.card_Ioi, Fin.card_Iio]
    simp
  simp only [fromBlocks_apply₁₂, hcard]
  exact congrArg (_ * ·) hminor

/-- The Pfaffian of a skew block matrix with zero diagonal blocks, in lexicographic block
order, is the determinant of its upper-right block times the sign
`(-1) ^ (n * (n - 1) / 2)`, where `n = Fintype.card α` (Haber, (16)). -/
theorem pfaffian_fromBlocks_offDiagonal (M : Matrix α α R) :
    ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).pfaffian =
      (-1) ^ (Fintype.card α * (Fintype.card α - 1) / 2) * M.det := by
  classical
  have fin_formula (n : ℕ) (N : Matrix (Fin n) (Fin n) R) :
      ((fromBlocks 0 N (-Nᵀ) 0).submatrix ofLex ofLex).pfaffian =
        (-1) ^ n.choose 2 * N.det := by
    induction n with
    | zero =>
      have : IsEmpty (Fin 0 ⊕ₗ Fin 0) := (ofLex : (Fin 0 ⊕ₗ Fin 0) ≃ _).isEmpty
      simp
    | succ n ih =>
      rw [pfaffian_fromBlocks_offDiagonal_succ, det_succ_row_zero,
        Nat.choose_succ_succ n 1, Nat.choose_one_right, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [ih, pow_add, pow_add]
      ring
  let e := Fintype.orderIsoFinOfCardEq α rfl
  have hblock :
      ((fromBlocks 0 M (-Mᵀ) 0).submatrix ofLex ofLex).submatrix
        (e.sumLexCongr e) (e.sumLexCongr e) =
      (fromBlocks 0 (M.submatrix e e) (-(M.submatrix e e)ᵀ) 0).submatrix ofLex ofLex := by
    have hmap : ofLex ∘ e.sumLexCongr e = Sum.map e e ∘ ofLex := by
      funext x
      simp only [Function.comp_apply, OrderIso.sumLexCongr_apply, ofLex_toLex]
    rw [submatrix_submatrix, hmap, fromBlocks_offDiagonal_submatrix_sumMap]
  rw [← pfaffian_submatrix_orderIso _ (e.sumLexCongr e), hblock, fin_formula,
    Nat.choose_two_right]
  exact congrArg (_ * ·) (det_submatrix_equiv_self e.toEquiv M)

end Matrix
