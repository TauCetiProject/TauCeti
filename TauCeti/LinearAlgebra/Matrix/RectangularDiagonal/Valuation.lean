/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.Determinant.Valuation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular diagonal matrices and valuations

Let `v` be a valuation on a field `K` and `D` a rectangular diagonal matrix over `K`. If every entry
of `D - Z` has valuation at most `ε`, then `Z` has rank at least the number of diagonal entries of
`D` of valuation larger than `ε`: the minor of `Z` on their rows and columns has a diagonal that
dominates every row, so it is nonzero (`Matrix.det_ne_zero_of_valuation_row`). The same holds for a
nonarchimedean absolute value with values in a linearly ordered semifield and `ε ≥ 0`, through the
valuation of its valuation ring, which orders the elements of `K` in the same way.

## Main results

* `Matrix.IsRectDiag.card_lt_valuation_rectDiag_le_rank_of_valuation_sub_le`: the rank bound for a
  valuation.
* `Matrix.IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le`: the rank bound for a
  nonarchimedean absolute value.
-/

public section

open Finset

namespace Matrix

variable {K : Type*} [Field K] {m n : ℕ} {D : Matrix (Fin m) (Fin n) K}

/-- **Rank of a perturbed rectangular diagonal matrix.** A matrix whose entries differ from those of
a rectangular diagonal matrix `D` by elements of valuation at most `ε` has rank at least the number
of diagonal entries of `D` of valuation larger than `ε`. -/
theorem IsRectDiag.card_lt_valuation_rectDiag_le_rank_of_valuation_sub_le {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} (hD : D.IsRectDiag)
    {Z : Matrix (Fin m) (Fin n) K} {ε : Γ₀} (hE : ∀ i j, v (D i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  -- enumerate the diagonal entries larger than `ε`; their columns exist
  set s : Finset (Fin m) := {i | ε < v (D.rectDiag i)}
  let e : Fin #s ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  have hgt (a : Fin #s) : ε < v (D.rectDiag (e a)) := (mem_filter.1 (s.orderEmbOfFin_mem rfl a)).2
  have hlt (a : Fin #s) : (e a : ℕ) < n :=
    not_imp_comm.1 (rectDiag_of_not_lt D) (v.ne_zero_iff.1 (hgt a).ne_zero)
  let e' : Fin #s ↪ Fin n :=
    ⟨fun a ↦ ⟨e a, hlt a⟩, fun a b hab ↦ e.injective (Fin.ext (Fin.mk.inj_iff.1 hab))⟩
  -- on these rows and columns the minor of `Z` has a dominant diagonal
  have hdiag (a : Fin #s) : v (Z.submatrix e e' a a) = v (D.rectDiag (e a)) := by
    have hDa : D.rectDiag (e a) = D (e a) (e' a) := rectDiag_of_lt D (hlt a)
    rw [hDa]
    refine v.map_eq_of_sub_lt ?_
    rw [submatrix_apply, v.map_sub_swap]
    exact (hE _ _).trans_lt (hDa ▸ hgt a)
  have hoff (a b : Fin #s) (hab : a ≠ b) :
      v (Z.submatrix e e' a b) < v (Z.submatrix e e' a a) := by
    have hD0 : D (e a) (e' b) = 0 := hD fun hval ↦ hab (e.injective (Fin.ext hval))
    have hZ := hE (e a) (e' b)
    rw [hD0, zero_sub, v.map_neg] at hZ
    exact hdiag a ▸ hZ.trans_lt (hgt a)
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  exact ⟨e, e', det_ne_zero_of_valuation_row _ v (fun a ↦ hdiag a ▸ (hgt a).ne_zero)
    (fun a b hba ↦ (hoff a b hba.ne').le) fun a b hab ↦ hoff a b hab.ne⟩

/-- **Rank of a perturbed rectangular diagonal matrix, for an absolute value.** For a nonarchimedean
absolute value, a matrix entrywise within `ε ≥ 0` of a rectangular diagonal matrix `D` has rank
at least the number of diagonal entries of `D` of absolute value larger than `ε`. -/
theorem IsRectDiag.card_lt_abv_rectDiag_le_rank_of_abv_sub_le {S : Type*} [Semifield S]
    [LinearOrder S] [IsStrictOrderedRing S] {v : AbsoluteValue K S} (hD : D.IsRectDiag)
    (hv : IsNonarchimedean v) {Z : Matrix (Fin m) (Fin n) K} {ε : S}
    (hε : 0 ≤ ε) (hE : ∀ i j, v (D i j - Z i j) ≤ ε) :
    #{i | ε < v (D.rectDiag i)} ≤ Z.rank := by
  -- the bound for the valuation `w` of the valuation ring, at the largest `w (D i j - Z i j)`
  set w := (v.valuationSubring hv).valuation
  let δ := univ.sup fun p : Fin m × Fin n ↦ w (D p.1 p.2 - Z p.1 p.2)
  refine (card_le_card fun i hi ↦ ?_).trans
    (hD.card_lt_valuation_rectDiag_le_rank_of_valuation_sub_le (v := w) (ε := δ) fun i j ↦
      le_sup (f := fun p : Fin m × Fin n ↦ w (D p.1 p.2 - Z p.1 p.2)) (mem_univ (i, j)))
  rw [mem_filter_univ] at hi ⊢
  have hi0 : D.rectDiag i ≠ 0 := v.pos_iff.1 (hε.trans_lt hi)
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (w.ne_zero_iff.2 hi0))).2 fun p _ ↦ ?_
  exact (lt_iff_lt_of_le_iff_le (v.valuation_valuationSubring_le_iff hv)).2
    ((hE p.1 p.2).trans_lt hi)

end Matrix
