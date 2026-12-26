/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Valuation.AbsoluteValue

/-!
# Rectangular diagonal matrices and nonarchimedean absolute values

Let `v` be a nonarchimedean absolute value on a field `K` and `D` a rectangular diagonal matrix over
`K`. If every entry of `D - Z` has absolute value at most `ε ≥ 0`, then `Z` has rank at least the
number of diagonal entries of `D` of absolute value larger than `ε`: the minor of `Z` on their rows
and columns has a diagonal that dominates every row, so it is nonzero
(`Matrix.det_ne_zero_of_valuation_row`).

## Main results

* `Matrix.IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le`: the rank bound.
-/

public section

open Finset

namespace Matrix

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ} {m n : ℕ}

/-- **Rank of a perturbed rectangular diagonal matrix.** For a nonarchimedean absolute value, a
matrix entrywise within `ε ≥ 0` of a rectangular diagonal matrix `D` has rank at least the number of
diagonal entries of `D` of absolute value larger than `ε`: on those rows and the matching columns
its minor has a dominant diagonal. -/
theorem IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le {D : Matrix (Fin m) (Fin n) K}
    (hD : D.IsRectDiag) (hv : IsNonarchimedean v) {Z : Matrix (Fin m) (Fin n) K} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ i j, v (D i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  -- enumerate the diagonal entries larger than `ε`; their columns exist
  set s : Finset (Fin m) := {i | ε < v (D.rectDiag i)}
  have hgt (a : Fin #s) : ε < v (D.rectDiag (s.orderEmbOfFin rfl a)) :=
    (mem_filter.1 (s.orderEmbOfFin_mem rfl a)).2
  have hlt (a : Fin #s) : ((s.orderEmbOfFin rfl a : Fin m) : ℕ) < n :=
    not_imp_comm.1 (rectDiag_of_not_lt D) (v.pos_iff.1 (hε.trans_lt (hgt a)))
  let e : Fin #s ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  let e' : Fin #s ↪ Fin n :=
    ⟨fun a ↦ ⟨e a, hlt a⟩, fun a b hab ↦ e.injective (Fin.ext (Fin.mk.inj_iff.1 hab))⟩
  -- on these rows and columns the minor of `Z` has a dominant diagonal
  have hdiag (a : Fin #s) : v (Z.submatrix e e' a a) = v (D.rectDiag (e a)) := by
    have hDa : D (e a) (e' a) = D.rectDiag (e a) := (rectDiag_of_lt D (hlt a)).symm
    rw [submatrix_apply, show Z (e a) (e' a) = D (e a) (e' a) + -(D (e a) (e' a) - Z (e a) (e' a))
      by abel, hDa]
    refine hv.add_eq_left_of_lt v.map_neg ?_
    rw [v.map_neg, ← hDa]
    exact (hE _ _).trans_lt (hDa ▸ hgt a)
  have hoff (a b : Fin #s) (hab : a ≠ b) :
      v (Z.submatrix e e' a b) < v (Z.submatrix e e' a a) := by
    have hD0 : D (e a) (e' b) = 0 := hD fun hval ↦ hab (e.injective (Fin.ext hval))
    rw [hdiag, submatrix_apply, ← v.map_neg,
      show -Z (e a) (e' b) = D (e a) (e' b) - Z (e a) (e' b) by rw [hD0, zero_sub]]
    exact (hE _ _).trans_lt (hgt a)
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨e, e', det_ne_zero_of_valuation_row _ (v.toValuation hv) (fun a ↦ ?_)
    (fun a b hba ↦ ?_) fun a b hab ↦ ?_⟩
  · rw [Ne, ← NNReal.coe_eq_zero, AbsoluteValue.coe_toValuation_apply, hdiag]
    exact (hε.trans_lt (hgt a)).ne'
  · rw [← NNReal.coe_le_coe, AbsoluteValue.coe_toValuation_apply,
      AbsoluteValue.coe_toValuation_apply]
    exact (hoff a b hba.ne').le
  · rw [← NNReal.coe_lt_coe, AbsoluteValue.coe_toValuation_apply,
      AbsoluteValue.coe_toValuation_apply]
    exact hoff a b hab.ne

end Matrix
