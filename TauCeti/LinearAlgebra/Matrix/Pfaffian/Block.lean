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
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Order.Sum.Order

/-!
# Pfaffians of block matrices

For an off-diagonal skew block matrix in lexicographic block order,
`Matrix.pfaffian_fromBlocks_offDiagonal` gives the Pfaffian as
`(-1) ^ (n * (n - 1) / 2) * det M`, where `M` is the upper-right block
and `n = Fintype.card α` is its size.
`Matrix.fromBlocks_offDiagonal_submatrix_of_eq_sumMap` identifies the blocks after
restriction along maps that preserve the two summands.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, (16) for the Pfaffian
  of an off-diagonal block matrix.
-/

public section

open Finset

namespace Matrix

/-- Restricting a lexicographically indexed off-diagonal block matrix along a map that
respects the summands restricts the upper-right block and preserves the negative transpose. -/
theorem fromBlocks_offDiagonal_submatrix_of_eq_sumMap {ι κ ι₁ κ₁ S : Type*} [Zero S] [Neg S]
    (M : Matrix ι κ S) {k : ι₁ ⊕ₗ κ₁ → ι ⊕ κ} {f : ι₁ → ι} {g : κ₁ → κ}
    (hk : k = Sum.map f g ∘ ofLex) :
    (fromBlocks 0 M (-Mᵀ) 0).submatrix k k =
      (fromBlocks 0 (M.submatrix f g) (-(M.submatrix f g)ᵀ) 0).submatrix ofLex ofLex := by
  rw [hk, ← submatrix_submatrix, fromBlocks_submatrix_sumMap]
  simp only [submatrix_zero, submatrix_neg, Pi.zero_apply, Pi.neg_apply, transpose_submatrix]

/-- The expansion indices after deleting the first left index split into the left tail
and the entire right block. -/
private theorem sum_lex_ne_inl_zero {n : ℕ} {S : Type*} [AddCommMonoid S]
    (f : {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0)} → S) :
    ∑ x, f x = (∑ i : {i : Fin (n + 1) // i ≠ 0},
        f ⟨toLex (Sum.inl i.val), by simpa using i.property⟩) +
      ∑ j : Fin (n + 1), f ⟨toLex (Sum.inr j), by simp⟩ := by
  let e : ({i : Fin (n + 1) // i ≠ 0} ⊕ Fin (n + 1)) ≃
      {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0)} :=
    ((Equiv.subtypeEquivRight fun _ ↦ by simp).sumCongr
      (Equiv.subtypeUnivEquiv fun _ ↦ by simp).symm).trans
        (toLex.trans OrderIso.subtypeSumLex.symm.toEquiv)
  rw [← e.sum_comp f, Fintype.sum_sum_type]
  simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    OrderIso.coe_toEquiv, OrderIso.subtypeSumLex_symm_apply_inl,
    OrderIso.subtypeSumLex_symm_apply_inr, Equiv.subtypeEquivRight_apply,
    Equiv.subtypeUnivEquiv_symm_apply]

/-- Removing the first left index and a right index from the lexicographic block order
gives the block order on the two remaining copies of `Fin n`. -/
private def offDiagonalMinorOrderIso {n : ℕ} (j : Fin (n + 1)) :
    Fin n ⊕ₗ Fin n ≃o
      {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)} := by
  let p (x : Fin (n + 1) ⊕ₗ Fin (n + 1)) :=
    x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)
  let left : {i : Fin (n + 1) // i ≠ 0} ≃o {i // p (toLex (Sum.inl i))} :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp [p]
      map_rel_iff' := Iff.rfl }
  let right : {i : Fin (n + 1) // i ≠ j} ≃o {i // p (toLex (Sum.inr i))} :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp [p]
      map_rel_iff' := Iff.rfl }
  exact (((finSuccAboveOrderIso 0).trans left).sumLexCongr
    ((finSuccAboveOrderIso j).trans right)).trans OrderIso.subtypeSumLex.symm

/-- On indices, `offDiagonalMinorOrderIso` skips the first left index and the right index `j`. -/
@[simp]
private theorem offDiagonalMinorOrderIso_apply {n : ℕ} (j : Fin (n + 1)) (x : Fin n ⊕ₗ Fin n) :
    (offDiagonalMinorOrderIso j x).val = toLex (Sum.map Fin.succ j.succAbove (ofLex x)) := by
  rw [offDiagonalMinorOrderIso]
  obtain ⟨i | i, rfl⟩ := toLex.surjective x <;>
    simp only [OrderIso.trans_apply, OrderIso.sumLexCongr_apply,
      OrderIso.subtypeSumLex_symm_apply_inl, OrderIso.subtypeSumLex_symm_apply_inr,
      finSuccAboveOrderIso_apply, ofLex_toLex, Sum.map_inl, Sum.map_inr,
      Fin.succAbove_zero_apply] <;>
    rw [← OrderIso.coe_toEquiv] <;>
    simp only [Equiv.subtypeEquivRight_apply]

variable {α R : Type*} [Fintype α] [LinearOrder α] [CommRing R]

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
  refine (sum_lex_ne_inl_zero (n := n) _).trans ?_
  simp only [A, submatrix_apply, ofLex_toLex, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero,
    zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ ↦ ?_
  let N := M.submatrix Fin.succ j.succAbove
  have hminor :
      (A.submatrix (Subtype.val :
        {x : Fin (n + 1) ⊕ₗ Fin (n + 1) // x ≠ toLex (Sum.inl 0) ∧ x ≠ toLex (Sum.inr j)} → _)
        Subtype.val).pfaffian =
      ((fromBlocks 0 N (-Nᵀ) 0).submatrix ofLex ofLex).pfaffian := by
    have hmap : (ofLex ∘ Subtype.val) ∘ offDiagonalMinorOrderIso j =
        Sum.map Fin.succ j.succAbove ∘ ofLex := by
      funext x
      simp only [Function.comp_apply, offDiagonalMinorOrderIso_apply, ofLex_toLex]
    rw [← pfaffian_submatrix_orderIso _ (offDiagonalMinorOrderIso j)]
    simp only [A, submatrix_submatrix]
    rw [fromBlocks_offDiagonal_submatrix_of_eq_sumMap M hmap]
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
    rw [submatrix_submatrix, fromBlocks_offDiagonal_submatrix_of_eq_sumMap M hmap]
  rw [← pfaffian_submatrix_orderIso _ (e.sumLexCongr e), hblock, fin_formula,
    Nat.choose_two_right]
  exact congrArg (_ * ·) (det_submatrix_equiv_self e.toEquiv M)

end Matrix
