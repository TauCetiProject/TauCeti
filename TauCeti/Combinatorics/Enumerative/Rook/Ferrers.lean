/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.Enumerative.Rook.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Rook numbers of Ferrers boards

A Ferrers board is a board whose columns, suitably ordered, have weakly increasing heights
`b₀ ≤ b₁ ≤ ⋯ ≤ b_{m-1}` and are aligned at one end. Its rook numbers `r_k` are the coefficients of
a polynomial with integer roots in the basis of the falling factorials
`(x)_i = x (x - 1) ⋯ (x - i + 1)`: `∑_{k ≤ m} r_k (x)_{m-k} = ∏_{i < m} (x + b_i - i)`.
Hence two Ferrers boards have the same rook numbers if and only if the multisets of the differences
`b_i - i` agree. Both statements are proved for boards given by their column heights and for the
boards of cells of Young diagrams.

## Main definitions

* `TauCeti.columnBoard b`: the board with `m` columns of heights `b 0, …, b (m - 1)`.

## Main results

* `TauCeti.sum_rookNumber_mul_descPochhammer_columnBoard`: the factorization, for weakly increasing
  column heights and over any commutative ring.
* `TauCeti.rookNumber_columnBoard_eq_iff`: two boards with `m` columns of weakly increasing heights
  have the same rook numbers if and only if the multisets of the `b i - i` are equal.
* `YoungDiagram.sum_rookNumber_mul_descPochhammer_cells`, `YoungDiagram.rookNumber_cells_eq_iff`:
  the same for the cells of Young diagrams with at most `m` rows, in terms of the row lengths.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4, Theorem 2.4.1 and Corollary 2.4.3.
* J. R. Goldman, J. T. Joichi and D. E. White, *Rook theory I: Rook equivalence of Ferrers boards*,
  Proc. Amer. Math. Soc. 52 (1975), 485–492.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {m : ℕ}

/-! ### Boards given by column heights -/

/-- The board with `m` columns of heights `b 0, …, b (m - 1)`: the cells `(r, i)` with `r < b i`.
For weakly increasing `b` it is a Ferrers board. -/
def columnBoard (b : Fin m → ℕ) : Finset (ℕ × Fin m) :=
  univ.biUnion fun i ↦ range (b i) ×ˢ {i}

@[simp]
theorem mem_columnBoard {b : Fin m → ℕ} {c : ℕ × Fin m} : c ∈ columnBoard b ↔ c.1 < b c.2 := by
  obtain ⟨r, i⟩ := c
  simp [columnBoard]

/-- The number of cells of a board is the sum of its column heights. -/
@[simp]
theorem card_columnBoard (b : Fin m → ℕ) : #(columnBoard b) = ∑ i, b i := by
  rw [columnBoard, card_biUnion fun i _ j _ hij ↦
    disjoint_product.2 (Or.inr (disjoint_singleton.2 hij))]
  simp

/-- A board with `m` columns has no placements of more than `m` rooks. -/
theorem rookNumber_columnBoard_eq_zero_of_lt (b : Fin m → ℕ) {k : ℕ} (hk : m < k) :
    (columnBoard b).rookNumber k = 0 :=
  rookNumber_eq_zero_of_card_image_snd_lt <| (card_le_univ _).trans_lt (by simpa using hk)

/-- Adding a last column which is at least as high as the others: `k` rooks on the other columns
leave all but `k` of its cells free. The identity is stated without subtraction. -/
theorem rookNumber_columnBoard_succ_add_mul (b : Fin (m + 1) → ℕ) (hb : ∀ i, b i ≤ b (Fin.last m))
    (k : ℕ) :
    (columnBoard b).rookNumber (k + 1) + k * (columnBoard (b ∘ Fin.castSucc)).rookNumber k =
      (columnBoard (b ∘ Fin.castSucc)).rookNumber (k + 1) +
        b (Fin.last m) * (columnBoard (b ∘ Fin.castSucc)).rookNumber k := by
  have hinit : {c ∈ columnBoard b | c.2 ≠ Fin.last m} = (columnBoard (b ∘ Fin.castSucc)).map
      ((Function.Embedding.refl ℕ).prodMap Fin.castSuccEmb) := by
    ext ⟨r, i⟩
    induction i using Fin.lastCases <;> simp [Fin.castSucc_ne_last]
  have hrows : (columnBoard b).image Prod.fst = range (b (Fin.last m)) := by
    ext r
    simp only [mem_image, mem_columnBoard, Prod.exists, exists_and_right, exists_eq_right,
      mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.trans_le (hb i), fun h ↦ ⟨_, h⟩⟩
  have h := rookNumber_succ_add_mul_eq_of_column (columnBoard b) (b := Fin.last m)
    (fun c hc ↦ mem_columnBoard.2 ((mem_columnBoard.1 hc).trans_le (hb _))) k
  simpa only [hinit, hrows, card_range, rookNumber_map_prodMap] using h

/-- **The Ferrers factorization** (Goldman–Joichi–White): for weakly increasing column heights
`b 0 ≤ ⋯ ≤ b (m - 1)`, the rook numbers are the coefficients of `∏ i, (x + b i - i)` in the basis
of falling factorials, `∑_{k ≤ m} r_k (x)_{m-k} = ∏ i, (x + b i - i)`. -/
theorem sum_rookNumber_mul_descPochhammer_columnBoard (R : Type*) [CommRing R] {b : Fin m → ℕ}
    (hb : Monotone b) :
    ∑ k ∈ range (m + 1), ((columnBoard b).rookNumber k : R[X]) * descPochhammer R (m - k) =
      ∏ i, (X + C ((b i : R) - (i : ℕ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set b' : Fin m → ℕ := b ∘ Fin.castSucc with hb'
    -- The two sides of the recurrence, for `m + 1` and `m` columns.
    have hrec (k : ℕ) : ((columnBoard b).rookNumber (k + 1) : R[X]) =
        (columnBoard b').rookNumber (k + 1) +
          ((b (Fin.last m) : R[X]) - k) * (columnBoard b').rookNumber k := by
      have h := congrArg (Nat.cast (R := R[X]))
        (rookNumber_columnBoard_succ_add_mul b (fun i ↦ hb (Fin.le_last i)) k)
      push_cast at h
      linear_combination h
    have hstep {k : ℕ} (hkm : k ≤ m) : descPochhammer R (m + 1 - k) =
        descPochhammer R (m - k) * (X - ((m : R[X]) - (k : R[X]))) := by
      rw [Nat.succ_sub hkm, descPochhammer_succ_right, Nat.cast_sub hkm]
    -- The placements on the first `m` columns, padded with the vanishing term `k = m + 1`.
    have hpad : ∑ k ∈ range (m + 1),
          ((columnBoard b').rookNumber k : R[X]) * descPochhammer R (m + 1 - k) =
        ∑ k ∈ range (m + 1),
          ((columnBoard b').rookNumber (k + 1) : R[X]) * descPochhammer R (m - k) +
            descPochhammer R (m + 1) := by
      have h := sum_range_succ' (fun k ↦
        ((columnBoard b').rookNumber k : R[X]) * descPochhammer R (m + 1 - k)) (m + 1)
      rw [sum_range_succ, rookNumber_columnBoard_eq_zero_of_lt b' m.lt_succ_self] at h
      simpa using h
    rw [Fin.prod_univ_castSucc, sum_range_succ']
    have ih' := ih (hb.comp Fin.strictMono_castSucc.monotone)
    simp only [Fin.val_castSucc, Fin.val_last, ← hb', Function.comp_apply] at ih' ⊢
    rw [← ih', sum_mul]
    simp only [Nat.add_sub_add_right, rookNumber_zero, Nat.cast_one, one_mul, Nat.sub_zero, hrec,
      add_mul, sum_add_distrib]
    rw [add_right_comm, ← hpad, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [hstep (Nat.lt_succ_iff.1 (mem_range.1 hk)), C_sub, C_eq_natCast, C_eq_natCast]
    ring

/-- Two sequences of natural numbers which vanish past `m` are equal if and only if the polynomials
`∑_{k ≤ m} r_k (x)_{m-k}` agree, since the falling factorials are linearly independent. -/
private theorem forall_eq_iff_sum_mul_descPochhammer_eq {r r' : ℕ → ℕ}
    (hr : ∀ k, m < k → r k = 0) (hr' : ∀ k, m < k → r' k = 0) :
    (∀ k, r k = r' k) ↔ ∑ k ∈ range (m + 1), (r k : ℤ[X]) * descPochhammer ℤ (m - k) =
      ∑ k ∈ range (m + 1), (r' k : ℤ[X]) * descPochhammer ℤ (m - k) := by
  refine ⟨fun h ↦ by simp only [h], fun h k ↦ ?_⟩
  rcases lt_or_ge m k with hk | hk
  · rw [hr k hk, hr' k hk]
  rw [← sum_range_reflect, ← sum_range_reflect (fun k ↦ (r' k : ℤ[X]) * _)] at h
  have hsub : ∀ i ∈ range (m + 1), m - (m + 1 - 1 - i) = i := by
    intro i hi
    have := mem_range.1 hi
    omega
  have h' : ∑ i ∈ range (m + 1), (r (m - i) : ℤ) • descPochhammer ℤ i =
      ∑ i ∈ range (m + 1), (r' (m - i) : ℤ) • descPochhammer ℤ i := by
    convert h using 1 <;> refine sum_congr rfl fun i hi ↦ ?_ <;>
      rw [hsub i hi, Nat.add_sub_cancel, zsmul_eq_mul, Int.cast_natCast]
  have := linearIndependent_iff'ₛ.1 (linearIndependent_descPochhammer ℤ) _ _ _ h' (m - k)
    (mem_range.2 (by omega))
  simpa [Nat.sub_sub_self hk] using this

/-- **Rook equivalence of Ferrers boards**: two boards with `m` columns of weakly increasing heights
have the same rook numbers if and only if the multisets of the differences `b i - i` are equal. -/
theorem rookNumber_columnBoard_eq_iff {b b' : Fin m → ℕ} (hb : Monotone b) (hb' : Monotone b') :
    (∀ k, (columnBoard b).rookNumber k = (columnBoard b').rookNumber k) ↔
      univ.val.map (fun i ↦ (b i : ℤ) - (i : ℕ)) =
        univ.val.map (fun i ↦ (b' i : ℤ) - (i : ℕ)) := by
  have hprod (b : Fin m → ℕ) : ∏ i, (X + C ((b i : ℤ) - (i : ℕ))) =
      (((univ.val.map fun i ↦ (b i : ℤ) - (i : ℕ)).map Neg.neg).map fun a ↦ X - C a).prod := by
    rw [Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ ↦ by
      simp only [Function.comp_apply, C_neg, sub_neg_eq_add])
  rw [forall_eq_iff_sum_mul_descPochhammer_eq (m := m)
      (fun _ ↦ rookNumber_columnBoard_eq_zero_of_lt b)
      (fun _ ↦ rookNumber_columnBoard_eq_zero_of_lt b'),
    sum_rookNumber_mul_descPochhammer_columnBoard ℤ hb,
    sum_rookNumber_mul_descPochhammer_columnBoard ℤ hb', hprod, hprod]
  refine ⟨fun h ↦ Multiset.map_injective neg_injective ?_, fun h ↦ by rw [h]⟩
  simpa only [roots_multiset_prod_X_sub_C] using congrArg roots h

end TauCeti

/-! ### Young diagrams -/

namespace YoungDiagram

open TauCeti

/-- The cells of a Young diagram with at most `m` rows have the rook numbers of the board whose
column heights are the lengths of the first `m` rows, in reverse order. -/
theorem rookNumber_cells_eq_rookNumber_columnBoard (μ : YoungDiagram) {m : ℕ}
    (hm : μ.colLen 0 ≤ m) (k : ℕ) :
    μ.cells.rookNumber k = (columnBoard fun i : Fin m ↦ μ.rowLen i.rev).rookNumber k := by
  have h : (μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding) =
      (columnBoard fun i : Fin m ↦ μ.rowLen i.rev).map
        ((Function.Embedding.refl ℕ).prodMap (Fin.revPerm.toEmbedding.trans Fin.valEmbedding)) := by
    ext ⟨r, j⟩
    simp only [mem_map, mem_columnBoard, mem_cells, Prod.exists, Equiv.coe_toEmbedding,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, Function.Embedding.coe_prodMap,
      Prod.map_apply, Function.Embedding.refl_apply, Function.Embedding.trans_apply,
      Fin.revPerm_apply, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, c, hac, rfl, rfl⟩
      exact ⟨c, Fin.rev ⟨a, (lt_colLen_zero_of_mem hac).trans_le hm⟩, by
        simpa [mem_iff_lt_rowLen] using hac⟩
    · rintro ⟨c, i, hi, rfl, rfl⟩
      exact ⟨_, _, mem_iff_lt_rowLen.2 hi, rfl, rfl⟩
  rw [← rookNumber_map_prodComm, h, rookNumber_map_prodMap]

private theorem monotone_rowLen_rev (μ : YoungDiagram) (m : ℕ) :
    Monotone fun i : Fin m ↦ μ.rowLen i.rev :=
  fun _ _ hij ↦ μ.rowLen_anti _ _ (Fin.rev_le_rev.2 hij)

/-- **The Ferrers factorization** (Goldman–Joichi–White) for the cells of a Young diagram `μ` with
at most `m` rows:
`∑_{k ≤ m} r_k (x)_{m-k} = ∏_{j < m} (x + μ.rowLen j + j + 1 - m)`. -/
theorem sum_rookNumber_mul_descPochhammer_cells (R : Type*) [CommRing R] (μ : YoungDiagram) {m : ℕ}
    (hm : μ.colLen 0 ≤ m) :
    ∑ k ∈ range (m + 1), (μ.cells.rookNumber k : R[X]) * descPochhammer R (m - k) =
      ∏ j ∈ range m, (X + C ((μ.rowLen j : R) + j + 1 - m)) := by
  simp only [rookNumber_cells_eq_rookNumber_columnBoard μ hm]
  rw [sum_rookNumber_mul_descPochhammer_columnBoard R (monotone_rowLen_rev μ m), prod_range,
    ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.cast_sub i.is_lt]
  push_cast
  ring_nf

/-- **Rook equivalence of Young diagrams**: two Young diagrams with at most `m` rows have the same
rook numbers if and only if the multisets of the `rowLen j + j`, for `j < m`, are equal. -/
theorem rookNumber_cells_eq_iff {μ ν : YoungDiagram} {m : ℕ} (hμ : μ.colLen 0 ≤ m)
    (hν : ν.colLen 0 ≤ m) :
    (∀ k, μ.cells.rookNumber k = ν.cells.rookNumber k) ↔
      (range m).val.map (fun j ↦ μ.rowLen j + j) = (range m).val.map (fun j ↦ ν.rowLen j + j) := by
  -- The two multisets of the column form are obtained from these by an injective map.
  have hshift (κ : YoungDiagram) :
      (univ : Finset (Fin m)).val.map (fun i ↦ (κ.rowLen (Fin.rev i) : ℤ) - (i : ℕ)) =
        ((range m).val.map fun j ↦ κ.rowLen j + j).map fun d : ℕ ↦ (d : ℤ) + 1 - m := by
    rw [Multiset.map_map, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, map_val,
      Multiset.map_map]
    conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev, Fin.valEmbedding_apply]
    omega
  simp only [rookNumber_cells_eq_rookNumber_columnBoard μ hμ,
    rookNumber_cells_eq_rookNumber_columnBoard ν hν]
  rw [rookNumber_columnBoard_eq_iff (monotone_rowLen_rev μ m) (monotone_rowLen_rev ν m), hshift,
    hshift]
  exact (Multiset.map_injective fun a b h ↦ by simpa using h).eq_iff

end YoungDiagram
