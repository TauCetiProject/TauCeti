/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfRowLens
import Mathlib.Order.SuccPred.Nat
import TauCeti.Order.SuccPred.IntermediateValue

/-!
# Young diagrams with distinct row lengths and the values `rowLen j + j`

Attach to a Young diagram `μ` and a number `m` the multiset of the values `μ.rowLen j + j`, for
`j < m`. Several diagrams with at most `m` rows can have the same multiset, but exactly one of them
has pairwise distinct nonzero row lengths. For Ferrers boards with at most `m` rows, two boards have
the same multiset exactly when they have the same rook numbers, so this singles out one board in
each class of rook equivalent Ferrers boards.

## Main results

* `YoungDiagram.existsUnique_map_rowLen_add_eq_and_strictAntiOn`: for every `μ` and `m`, there is
  exactly one Young diagram with at most `m` rows, with the same multiset of values `rowLen j + j`
  for `j < m` as `μ`, and with pairwise distinct nonzero row lengths.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.4, Corollary 2.4.5.
* J. R. Goldman, J. T. Joichi and D. E. White, *Rook theory I: Rook equivalence of Ferrers boards*,
  Proc. Amer. Math. Soc. 52 (1975), 485–492.
* C. Defant, AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/InclusionExclusion/ShiftedSequence.lean`:
  `YoungDiagram.existsUnique_map_rowLen_add_eq_and_strictAntiOn` corresponds to
  `EnumerativeCombinatorics.existsUnique_shift_multiset_eq`, which is about weakly increasing lists
  instead of Young diagrams, and its proof follows the one given there.
-/

public section

open Finset

namespace YoungDiagram

variable {μ ν : YoungDiagram} {m n : ℕ}

/-- The empty rows `j ≥ n` contribute the values `rowLen j + j = j`. -/
private theorem map_rowLen_add_range_add (hμ : μ.colLen 0 ≤ n) (k : ℕ) :
    (range (n + k)).val.map (fun j ↦ μ.rowLen j + j) =
      (range n).val.map (fun j ↦ μ.rowLen j + j) + (Multiset.range k).map (n + ·) := by
  rw [range_val, range_val, Multiset.range_add, Multiset.map_add, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun j _ ↦ ?_)
  simp [rowLen_eq_zero_iff.2 (hμ.trans (Nat.le_add_right n j))]

/-- If the nonzero row lengths are distinct, then `rowLen j + j` is weakly decreasing on the
nonempty rows. -/
private theorem antitoneOn_rowLen_add (hμ : StrictAntiOn μ.rowLen (Set.Iio (μ.colLen 0))) :
    AntitoneOn (fun j ↦ μ.rowLen j + j) (Set.Iio (μ.colLen 0)) :=
  antitoneOn_of_add_one_le Set.ordConnected_Iio fun j _ hj hj' ↦ by
    have := hμ hj hj' j.lt_succ_self
    omega

/-- If the nonzero row lengths are distinct, then the number of rows is a lower bound for the values
`rowLen j + j`. -/
private theorem colLen_zero_le_rowLen_add (hμ : StrictAntiOn μ.rowLen (Set.Iio (μ.colLen 0)))
    (j : ℕ) : μ.colLen 0 ≤ μ.rowLen j + j := by
  by_cases hj : j < μ.colLen 0
  · have hlast : μ.colLen 0 - 1 < μ.colLen 0 := by omega
    have : μ.rowLen (μ.colLen 0 - 1) + (μ.colLen 0 - 1) ≤ μ.rowLen j + j :=
      antitoneOn_rowLen_add hμ hj hlast (Nat.le_sub_one_of_lt hj)
    have := rowLen_pos_iff.2 hlast
    omega
  · omega

/-- If `ν` has at most `m` rows and distinct nonzero row lengths, then every diagram with the same
multiset of values `rowLen j + j`, for `j < m`, has at least as many rows as `ν`. -/
private theorem colLen_zero_le_of_map_rowLen_add_eq
    (hν : StrictAntiOn ν.rowLen (Set.Iio (ν.colLen 0))) (hνm : ν.colLen 0 ≤ m)
    (h : (range m).val.map (fun j ↦ μ.rowLen j + j) = (range m).val.map fun j ↦ ν.rowLen j + j) :
    ν.colLen 0 ≤ μ.colLen 0 := by
  obtain hlt | hle := lt_or_ge (μ.colLen 0) m
  · -- The first empty row of `μ` contributes the value `μ.colLen 0`.
    have hmem : _ ∈ (range m).val.map fun j ↦ μ.rowLen j + j :=
      Multiset.mem_map_of_mem _ (mem_range.2 hlt)
    rw [h] at hmem
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 hmem
    rw [rowLen_eq_zero_iff.2 le_rfl, zero_add] at hj
    exact hj ▸ colLen_zero_le_rowLen_add hν j
  · exact hνm.trans hle

/-- A diagram with at most `m` rows and distinct nonzero row lengths is determined by its multiset
of values `rowLen j + j`, for `j < m`. -/
private theorem eq_of_map_rowLen_add_eq (hμ : StrictAntiOn μ.rowLen (Set.Iio (μ.colLen 0)))
    (hμm : μ.colLen 0 ≤ m) (hν : StrictAntiOn ν.rowLen (Set.Iio (ν.colLen 0)))
    (hνm : ν.colLen 0 ≤ m)
    (h : (range m).val.map (fun j ↦ μ.rowLen j + j) = (range m).val.map fun j ↦ ν.rowLen j + j) :
    μ = ν := by
  have hn : μ.colLen 0 = ν.colLen 0 :=
    (colLen_zero_le_of_map_rowLen_add_eq hμ hμm h.symm).antisymm
      (colLen_zero_le_of_map_rowLen_add_eq hν hνm h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hμm
  rw [map_rowLen_add_range_add le_rfl, map_rowLen_add_range_add hn.ge, add_left_inj] at h
  simp only [range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.coe_eq_coe] at h
  have hsorted {ξ : YoungDiagram} (hξ : StrictAntiOn ξ.rowLen (Set.Iio (ξ.colLen 0))) :
      ((List.range (ξ.colLen 0)).map fun j ↦ ξ.rowLen j + j).Pairwise (· ≥ ·) :=
    List.pairwise_map.2 <| List.pairwise_lt_range.imp_of_mem fun hi hj hij ↦
      antitoneOn_rowLen_add hξ (List.mem_range.1 hi) (List.mem_range.1 hj) hij.le
  have hlist := h.eq_of_pairwise' (hsorted hμ) (hn ▸ hsorted hν)
  refine rowLen_injective (funext fun j ↦ ?_)
  by_cases hj : j < μ.colLen 0
  · simpa using List.map_inj_left.1 hlist j (List.mem_range.2 hj)
  · rw [rowLen_eq_zero_iff.2 (not_lt.1 hj), rowLen_eq_zero_iff.2 (hn ▸ not_lt.1 hj)]

/-- The values `rowLen j + j` for `j < m` include all numbers smaller than `m` from any of them
on. -/
private theorem mem_map_rowLen_add_of_le (hn : n ∈ (range m).val.map fun j ↦ μ.rowLen j + j)
    {v : ℕ} (hnv : n ≤ v) (hv : v < m) : v ∈ (range m).val.map fun j ↦ μ.rowLen j + j := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hn
  have him : i < m := mem_range.1 hi
  obtain ⟨j, hj, rfl⟩ := Nat.exists_mem_Icc_eq_of_le_succ (f := fun j ↦ μ.rowLen j + j)
    (Nat.le_sub_one_of_lt him)
    (fun j _ _ ↦ by
      have := μ.rowLen_anti j (j + 1) j.le_succ
      simp only [Nat.succ_eq_succ]
      omega)
    hnv (by omega)
  exact Multiset.mem_map_of_mem _ (mem_range.2 (by have := hj.2; omega))

/-- Every multiset of `n` numbers that are at least `n` is the multiset of values `rowLen j + j`,
for `j < n`, of a Young diagram with at most `n` rows and distinct nonzero row lengths. -/
private theorem exists_strictAntiOn_map_rowLen_add_eq {S : Multiset ℕ} (hcard : S.card = n)
    (hS : ∀ x ∈ S, n ≤ x) :
    ∃ ν : YoungDiagram, ν.colLen 0 ≤ n ∧ (range n).val.map (fun j ↦ ν.rowLen j + j) = S ∧
      StrictAntiOn ν.rowLen (Set.Iio (ν.colLen 0)) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List ℕ, l.Pairwise (· ≥ ·) ∧ (l : Multiset ℕ) = S :=
    ⟨S.sort (· ≥ ·), S.pairwise_sort _, S.sort_eq _⟩
  obtain rfl : l.length = n := by simpa using hcard
  have hle (j : Fin l.length) : l.length ≤ l[j] := hS _ (List.getElem_mem _)
  have hanti : StrictAnti fun j : Fin l.length ↦ l[j] - (j : ℕ) := fun i j hij ↦ by
    have : l[j] ≤ l[i] := List.pairwise_iff_getElem.1 hl i j _ _ hij
    have := hle j
    dsimp only
    omega
  have hcol := colLen_zero_ofRowLensFin_le _ hanti.antitone
  refine ⟨ofRowLensFin _ hanti.antitone, hcol, ?_, fun i hi j hj hij ↦ ?_⟩
  · rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, map_val, Multiset.map_map]
    trans univ.val.map fun j : Fin l.length ↦ l[j]
    · refine Multiset.map_congr rfl fun j _ ↦ ?_
      have := hle j
      simp only [Function.comp_apply, Fin.valEmbedding_apply, rowLen_ofRowLensFin]
      omega
    · simp [Fin.univ_val_map]
  · have hi' := rowLen_ofRowLensFin _ hanti.antitone ⟨i, hi.trans_le hcol⟩
    have hj' := rowLen_ofRowLensFin _ hanti.antitone ⟨j, hj.trans_le hcol⟩
    rw [hi', hj']
    exact hanti (Fin.mk_lt_mk.2 hij)

/-- **Exactly one Young diagram with at most `m` rows and distinct nonzero row lengths has the same
multiset of values `rowLen j + j` as a given diagram.** For every Young diagram `μ` and every
`m`, there is exactly one Young diagram `ν` with at most `m` rows, with pairwise distinct nonzero
row lengths, and such that the multisets of the `ν.rowLen j + j` and of the `μ.rowLen j + j`, for
`j < m`, are equal. -/
theorem existsUnique_map_rowLen_add_eq_and_strictAntiOn (μ : YoungDiagram) (m : ℕ) :
    ∃! ν : YoungDiagram, ν.colLen 0 ≤ m ∧
      (range m).val.map (fun j ↦ ν.rowLen j + j) = (range m).val.map (fun j ↦ μ.rowLen j + j) ∧
      StrictAntiOn ν.rowLen (Set.Iio (ν.colLen 0)) := by
  set M := (range m).val.map fun j ↦ μ.rowLen j + j with hM
  -- `n` is the least element of `M`, or `m` if that is smaller; it is the number of rows of `ν`.
  obtain ⟨n, hn, hmin⟩ : ∃ n, (n = m ∨ n ∈ M) ∧ ∀ x, x = m ∨ x ∈ M → n ≤ x := by
    have h : ∃ n, n = m ∨ n ∈ M := ⟨m, .inl rfl⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun _ ↦ Nat.find_min' h⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hmin m (.inl rfl))
  have hsub : (Multiset.range k).map (n + ·) ≤ M := by
    refine (Multiset.le_iff_subset ((Multiset.nodup_range k).map (add_right_injective n))).2 ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
    have := Multiset.mem_range.1 hi
    exact mem_map_rowLen_add_of_le (hn.resolve_left (by omega)) (by omega) (by omega)
  obtain ⟨S, hS⟩ := Multiset.le_iff_exists_add.1 hsub
  have hcard : S.card = n := by
    have := congrArg Multiset.card hS
    simp only [hM, Multiset.card_map, card_val, card_range, Multiset.card_add,
      Multiset.card_range] at this
    omega
  obtain ⟨ν, hν, hνS, hνanti⟩ := exists_strictAntiOn_map_rowLen_add_eq hcard fun x hx ↦
    hmin x (.inr (hS ▸ Multiset.mem_add.2 (.inr hx)))
  have hνM : (range (n + k)).val.map (fun j ↦ ν.rowLen j + j) = M := by
    rw [map_rowLen_add_range_add hν, hνS, hS, add_comm]
  exact ⟨ν, ⟨hν.trans (n.le_add_right k), hνM, hνanti⟩, fun ξ ⟨hξ, hξM, hξanti⟩ ↦
    eq_of_map_rowLen_add_eq hξanti hξ hνanti (hν.trans (n.le_add_right k)) (hξM.trans hνM.symm)⟩

end YoungDiagram
