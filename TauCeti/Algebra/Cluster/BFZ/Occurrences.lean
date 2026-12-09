/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Word
public import TauCeti.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin

/-!
# Occurrence coordinates for signed BFZ words

For each simple index, enumerate its positions in increasing order, including its single
negative-prefix position. The sign of a letter does not affect its occurrence number.
Consecutive occurrence numbers give precisely the BFZ successor; the last occurrence has
terminal successor. Thus an occurrence is exchangeable exactly when it lies in the actual
word and is not last. This supplies the per-colour vertex coordinates for assembling the
one-letter factors of a BFZ word.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §2.2, preceding Definition 2.2.
-/

public section

namespace List

variable {r : ℕ}

/-- Positions of one absolute simple index, counting both signs and the negative prefix. -/
def bfzOccurrencePositions (w : List (Fin r × Bool)) (i : Fin r) :
    Finset (Fin (r + w.length)) :=
  Finset.univ.filter fun k ↦ (bfzLetter w k).1 = i

/-- Occurrence membership depends only on the absolute simple index. -/
@[simp]
theorem mem_bfzOccurrencePositions (w : List (Fin r × Bool)) (i : Fin r)
    (k : Fin (r + w.length)) :
    k ∈ bfzOccurrencePositions w i ↔ (bfzLetter w k).1 = i := by
  simp only [bfzOccurrencePositions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The occurrences consist of the word's letters of that colour and its one prefix position. -/
@[simp]
theorem card_bfzOccurrencePositions (w : List (Fin r × Bool)) (i : Fin r) :
    (bfzOccurrencePositions w i).card = (w.map Prod.fst).count i + 1 := by
  have hw : (w.map Prod.fst).count i =
      (Finset.univ.filter fun k : Fin w.length ↦ (w.get k).1 = i).card := by
    simpa only [List.get_eq_getElem, List.ofFn_getElem_eq_map] using
      List.count_ofFn (fun k : Fin w.length ↦ (w.get k).1) i
  have hp : (Finset.univ.filter fun k : Fin r ↦ k.rev = i) = {i.rev} := by
    ext k
    simp [Fin.rev_eq_iff]
  rw [bfzOccurrencePositions, Finset.card_filter, Fin.sum_univ_add]
  simp only [bfzLetter_castAdd, bfzLetter_natAdd, ← Finset.card_filter]
  rw [hp, Finset.card_singleton, ← hw, Nat.add_comm]

/-- Every simple index has its negative-prefix occurrence, even in an empty word. -/
theorem bfzOccurrencePositions_nonempty (w : List (Fin r × Bool)) (i : Fin r) :
    (bfzOccurrencePositions w i).Nonempty := by
  refine ⟨i.rev.castAdd w.length, ?_⟩
  simp

/-- The canonical increasing enumeration of positions of a fixed absolute simple index. -/
def bfzOccurrence (w : List (Fin r × Bool)) (i : Fin r) :
    Fin (bfzOccurrencePositions w i).card ↪o Fin (r + w.length) :=
  (bfzOccurrencePositions w i).orderEmbOfFin rfl

/-- Enumerated occurrences have the specified simple index. -/
@[simp]
theorem bfzLetter_bfzOccurrence_fst (w : List (Fin r × Bool)) (i : Fin r)
    (n : Fin (bfzOccurrencePositions w i).card) :
    (bfzLetter w (bfzOccurrence w i n)).1 = i := by
  exact (mem_bfzOccurrencePositions w i _).mp
    (Finset.orderEmbOfFin_mem _ rfl n)

/-- The occurrence enumeration covers exactly the positions of its simple index. -/
@[simp]
theorem range_bfzOccurrence (w : List (Fin r × Bool)) (i : Fin r) :
    Set.range (bfzOccurrence w i) = {k | (bfzLetter w k).1 = i} := by
  rw [bfzOccurrence, Finset.range_orderEmbOfFin]
  ext k
  exact mem_bfzOccurrencePositions w i k

/-- Every position of a given colour is some enumerated occurrence of that colour. -/
theorem exists_bfzOccurrence_eq_of_bfzLetter_fst_eq (w : List (Fin r × Bool)) (i : Fin r)
    {k : Fin (r + w.length)} (hk : (bfzLetter w k).1 = i) :
    ∃ n, bfzOccurrence w i n = k := by
  have h : k ∈ Set.range (bfzOccurrence w i) := by
    simpa only [range_bfzOccurrence, Set.mem_ofPred_eq] using hk
  exact Set.mem_range.mp h

/-- An occurrence is specified by its colour and the number of equal-colour positions before it. -/
theorem bfzOccurrence_eq_iff (w : List (Fin r × Bool)) (i : Fin r)
    (n : Fin (bfzOccurrencePositions w i).card) (k : Fin (r + w.length)) :
    bfzOccurrence w i n = k ↔ (bfzLetter w k).1 = i ∧
      ((bfzOccurrencePositions w i).filter (fun j ↦ j < k)).card = n := by
  simpa only [bfzOccurrence, mem_bfzOccurrencePositions] using
    Finset.orderEmbOfFin_eq_iff (bfzOccurrencePositions w i) rfl n k

/-- Occurrence zero is the distinguished negative-prefix position, independently of the
proof of the cardinality bound. -/
@[simp]
theorem bfzOccurrence_zero (w : List (Fin r × Bool)) (i : Fin r)
    (h : 0 < (bfzOccurrencePositions w i).card) :
    bfzOccurrence w i ⟨0, h⟩ = i.rev.castAdd w.length := by
  apply (bfzOccurrence_eq_iff w i ⟨0, h⟩ _).mpr
  refine ⟨by simp, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hlt
  have hklt : (k : ℕ) < r :=
    (Fin.lt_def.mp hlt).trans (by simpa only [Fin.val_castAdd] using i.rev.isLt)
  exact (ne_of_lt hlt) ((bfzLetter_fst_eq_iff_of_lt w i hklt).mp
    ((mem_bfzOccurrencePositions w i k).mp hk))

/-- Successive occurrence numbers are successive BFZ positions of that simple index. -/
theorem bfzSuccessor_bfzOccurrence_succ (w : List (Fin r × Bool)) (i : Fin r)
    (n : Fin (bfzOccurrencePositions w i).card)
    (hn : (n : ℕ) + 1 < (bfzOccurrencePositions w i).card) :
    bfzSuccessor w (bfzOccurrence w i n) =
      bfzOccurrence w i ⟨(n : ℕ) + 1, hn⟩ := by
  rw [bfzSuccessor_eq_iff]
  refine ⟨(bfzOccurrence w i).strictMono
    (Fin.lt_def.mpr (Nat.lt_succ_self _)), by simp, ?_⟩
  intro k hnk hk
  have hki : (bfzLetter w k).1 = i := hk.trans (bfzLetter_bfzOccurrence_fst w i n)
  obtain ⟨m, rfl⟩ :=
    exists_bfzOccurrence_eq_of_bfzLetter_fst_eq w i hki
  apply (bfzOccurrence w i).monotone
  have hnm : n < m := (bfzOccurrence w i).lt_iff_lt.mp hnk
  simpa only [Fin.le_def, Fin.val_mk] using Nat.succ_le_of_lt (Fin.lt_def.mp hnm)

/-- Every original word position is the successor of a preceding occurrence of its colour. -/
theorem exists_bfzSuccessor_eq_of_le (w : List (Fin r × Bool))
    {l : Fin (r + w.length)} (hl : r ≤ (l : ℕ)) :
    ∃ k, bfzSuccessor w k = l := by
  let i := (bfzLetter w l).1
  obtain ⟨⟨_ | m, hm⟩, hn⟩ := exists_bfzOccurrence_eq_of_bfzLetter_fst_eq w i rfl
  · have hlEq := hn.symm.trans (bfzOccurrence_zero w i hm)
    exact False.elim ((not_le_of_gt i.rev.isLt) (by simpa only [hlEq, Fin.val_castAdd] using hl))
  · refine ⟨bfzOccurrence w i ⟨m, Nat.lt_of_succ_lt hm⟩, ?_⟩
    rw [bfzSuccessor_bfzOccurrence_succ w i _ hm, hn]

/-- An enumerated occurrence is terminal exactly when its occurrence number is last. -/
theorem bfzSuccessor_bfzOccurrence_eq_top_iff (w : List (Fin r × Bool)) (i : Fin r)
    (n : Fin (bfzOccurrencePositions w i).card) :
    bfzSuccessor w (bfzOccurrence w i n) = ⊤ ↔
      (n : ℕ) + 1 = (bfzOccurrencePositions w i).card := by
  constructor
  · intro h
    by_contra hn
    have hlt : (n : ℕ) + 1 < (bfzOccurrencePositions w i).card := by omega
    have hs := bfzSuccessor_bfzOccurrence_succ w i n hlt
    rw [h] at hs
    exact WithTop.top_ne_coe hs
  · intro hn
    rw [bfzSuccessor_eq_top_iff]
    intro k hnk hk
    have hki : (bfzLetter w k).1 = i := hk.trans (bfzLetter_bfzOccurrence_fst w i n)
    obtain ⟨m, rfl⟩ :=
      exists_bfzOccurrence_eq_of_bfzLetter_fst_eq w i hki
    have hnm : n < m := (bfzOccurrence w i).lt_iff_lt.mp hnk
    have _hm := m.isLt
    omega

/-- An occurrence is exchangeable exactly when it is in the actual word and is not last. -/
theorem isBfzExchangeable_bfzOccurrence_iff (w : List (Fin r × Bool)) (i : Fin r)
    (n : Fin (bfzOccurrencePositions w i).card) :
    IsBfzExchangeable w (bfzOccurrence w i n) ↔
      r ≤ (bfzOccurrence w i n : ℕ) ∧
        (n : ℕ) + 1 < (bfzOccurrencePositions w i).card := by
  rw [isBfzExchangeable_iff]
  have ht := not_congr (bfzSuccessor_bfzOccurrence_eq_top_iff w i n)
  simp only [bfzSuccessor_eq_top_iff, not_forall, not_not, exists_prop] at ht
  rw [ht]
  have hn := n.isLt
  omega

/-- The final occurrence of colour `i` in `w` (or its negative prefix when `i` does not appear
in `w`). -/
def bfzLastOccurrence (w : List (Fin r × Bool)) (i : Fin r) : Fin (r + w.length) :=
  (bfzOccurrencePositions w i).max' (bfzOccurrencePositions_nonempty w i)

/-- The last occurrence of colour `i` has colour `i`. -/
@[simp]
theorem bfzLetter_bfzLastOccurrence_fst (w : List (Fin r × Bool)) (i : Fin r) :
    (bfzLetter w (bfzLastOccurrence w i)).1 = i :=
  (mem_bfzOccurrencePositions w i _).mp (Finset.max'_mem _ _)

/-- Every position precedes or equals the last occurrence of its colour. -/
theorem le_bfzLastOccurrence (w : List (Fin r × Bool)) {k : Fin (r + w.length)} :
    k ≤ bfzLastOccurrence w (bfzLetter w k).1 :=
  Finset.le_max' _ k ((mem_bfzOccurrencePositions w (bfzLetter w k).1 k).mpr rfl)

/-- The last occurrence of colour `i` has terminal successor. -/
@[simp]
theorem bfzSuccessor_bfzLastOccurrence (w : List (Fin r × Bool)) (i : Fin r) :
    bfzSuccessor w (bfzLastOccurrence w i) = ⊤ := by
  rw [bfzSuccessor_eq_top_iff]
  intro l hlt hcol
  have hle : l ≤ bfzLastOccurrence w i := by
    rw [bfzLetter_bfzLastOccurrence_fst] at hcol
    exact hcol ▸ le_bfzLastOccurrence w
  exact not_lt_of_ge hle hlt

/-- The last occurrence of colour `i` is the unique position of colour `i` with terminal
successor. -/
theorem bfzLastOccurrence_eq_iff (w : List (Fin r × Bool)) (i : Fin r)
    (k : Fin (r + w.length)) :
    bfzLastOccurrence w i = k ↔ (bfzLetter w k).1 = i ∧ bfzSuccessor w k = ⊤ := by
  constructor
  · rintro rfl
    exact ⟨bfzLetter_bfzLastOccurrence_fst w i, bfzSuccessor_bfzLastOccurrence w i⟩
  · rintro ⟨hkc, hkt⟩
    apply le_antisymm
    · by_contra hlt
      exact ((bfzSuccessor_eq_top_iff w k).mp hkt _ (not_le.mp hlt)
        (by simp [hkc])).elim
    · exact hkc ▸ le_bfzLastOccurrence w

/-- Every exchangeable position lies strictly before the last occurrence of its colour. -/
theorem lt_bfzLastOccurrence_of_isBfzExchangeable (w : List (Fin r × Bool))
    {k : Fin (r + w.length)} (hk : IsBfzExchangeable w k) :
    k < bfzLastOccurrence w (bfzLetter w k).1 :=
  lt_of_le_of_ne (le_bfzLastOccurrence w) fun h ↦ by
    obtain ⟨_, l, hkl, hcol⟩ := (isBfzExchangeable_iff w k).mp hk
    have hle : l ≤ bfzLastOccurrence w (bfzLetter w k).1 :=
      hcol ▸ le_bfzLastOccurrence w
    exact not_lt_of_ge (h ▸ hle) hkl

/-- In the empty word, the last occurrence of colour `i` is its negative-prefix position. -/
@[simp]
theorem bfzLastOccurrence_nil (i : Fin r) :
    bfzLastOccurrence ([] : List (Fin r × Bool)) i = i.rev.castAdd 0 := by
  have hi : ([].bfzLetter (i.rev.castAdd ([].length))).1 = i := by
    rw [bfzLetter_castAdd, Fin.rev_rev]
  refine (bfzLastOccurrence_eq_iff [] i _).mpr ⟨hi, ?_⟩
  rw [bfzSuccessor_eq_top_iff]
  intro l hlt hl
  have hl' : (l : ℕ) < r := by simp
  have hle := (bfzLetter_fst_eq_iff_of_lt ([] : List (Fin r × Bool)) i hl').mp (hl.trans hi)
  exact (ne_of_gt hlt) (by simp [hle])

private theorem bfzOccurrencePositions_before_nonempty (w : List (Fin r × Bool)) (i : Fin r)
    (m : Fin w.length) :
    ((bfzOccurrencePositions w i).filter (· < m.natAdd r)).Nonempty :=
  ⟨i.rev.castAdd w.length, Finset.mem_filter.mpr
    ⟨by simp, Fin.lt_def.mpr (lt_of_lt_of_le i.rev.isLt (Nat.le_add_right r m))⟩⟩

/-- The latest occurrence of colour `i` strictly before actual-word position `m`. -/
def bfzLastOccurrenceBefore (w : List (Fin r × Bool)) (i : Fin r) (m : Fin w.length) :
    Fin (r + w.length) :=
  ((bfzOccurrencePositions w i).filter (· < m.natAdd r)).max'
    (bfzOccurrencePositions_before_nonempty w i m)

/-- The latest occurrence of colour `i` before `m` has colour `i`. -/
@[simp]
theorem bfzLetter_bfzLastOccurrenceBefore_fst (w : List (Fin r × Bool)) (i : Fin r)
    (m : Fin w.length) :
    (bfzLetter w (bfzLastOccurrenceBefore w i m)).1 = i :=
  (mem_bfzOccurrencePositions w i _).mp
    (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- The latest occurrence of colour `i` before `m` precedes `m.natAdd r`. -/
theorem bfzLastOccurrenceBefore_lt (w : List (Fin r × Bool)) (i : Fin r) (m : Fin w.length) :
    bfzLastOccurrenceBefore w i m < m.natAdd r :=
  (Finset.mem_filter.mp (Finset.max'_mem
    ((bfzOccurrencePositions w i).filter (· < m.natAdd r))
    (bfzOccurrencePositions_before_nonempty w i m))).2

/-- Characterize `bfzLastOccurrenceBefore w i m` as the unique position of colour `i` strictly
before `m.natAdd r` whose successor is at least `m.natAdd r`. -/
theorem bfzLastOccurrenceBefore_eq_iff (w : List (Fin r × Bool)) (i : Fin r)
    (m : Fin w.length) (u : Fin (r + w.length)) :
    bfzLastOccurrenceBefore w i m = u ↔
      (bfzLetter w u).1 = i ∧ u < m.natAdd r ∧
        (m.natAdd r : WithTop (Fin (r + w.length))) ≤ bfzSuccessor w u := by
  constructor
  · rintro rfl
    refine ⟨bfzLetter_bfzLastOccurrenceBefore_fst w i m,
      bfzLastOccurrenceBefore_lt w i m, ?_⟩
    by_contra hlt
    have hlt' : bfzSuccessor w (bfzLastOccurrenceBefore w i m) < m.natAdd r := not_le.mp hlt
    obtain ⟨l, hl, hlm⟩ := WithTop.lt_iff_exists_coe.mp hlt'
    obtain ⟨hul, hcol⟩ := lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hl
    have hle : l ≤ bfzLastOccurrenceBefore w i m :=
      Finset.le_max' ((bfzOccurrencePositions w i).filter (· < m.natAdd r)) l
        (Finset.mem_filter.mpr
          ⟨(mem_bfzOccurrencePositions w i l).mpr
            (hcol.trans (bfzLetter_bfzLastOccurrenceBefore_fst w i m)),
            WithTop.coe_lt_coe.mp hlm⟩)
    exact (not_le_of_gt hul) hle
  · rintro ⟨hu_c, hu_lt, hu_succ⟩
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun l hl ↦ ?_
      simp only [Finset.mem_filter, mem_bfzOccurrencePositions] at hl
      by_contra hlt
      have hul : u < l := not_le.mp hlt
      have hs : (m.natAdd r : WithTop (Fin (r + w.length))) ≤ l :=
        le_trans hu_succ (bfzSuccessor_le w hul (hl.1.trans hu_c.symm))
      exact not_lt_of_ge (WithTop.coe_le_coe.mp hs) hl.2
    · exact Finset.le_max' _ u (Finset.mem_filter.mpr
        ⟨(mem_bfzOccurrencePositions w i u).mpr hu_c, hu_lt⟩)

/-- The latest occurrence of `(w.get m).1` before `m` has `m.natAdd r` as its successor. -/
theorem bfzSuccessor_bfzLastOccurrenceBefore (w : List (Fin r × Bool)) (m : Fin w.length) :
    bfzSuccessor w (bfzLastOccurrenceBefore w (w.get m).1 m) = m.natAdd r := by
  rw [bfzSuccessor_eq_iff]
  refine ⟨bfzLastOccurrenceBefore_lt w (w.get m).1 m, by simp, fun j hj hjc ↦ ?_⟩
  by_contra hlt
  have hjm : j < m.natAdd r := not_le.mp hlt
  have hle : j ≤ bfzLastOccurrenceBefore w (w.get m).1 m :=
    Finset.le_max' _ j (Finset.mem_filter.mpr
      ⟨(mem_bfzOccurrencePositions w (w.get m).1 j).mpr (by simpa using hjc), hjm⟩)
  exact (not_le_of_gt hj) hle

/-- If `u` is the latest occurrence of its colour before `m` and `m` has the same colour, then
`m.natAdd r` is the successor of `u`. -/
theorem bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq (w : List (Fin r × Bool)) (m : Fin w.length)
    {u : Fin (r + w.length)} (hc : (w.get m).1 = (bfzLetter w u).1)
    (hu : bfzLastOccurrenceBefore w (bfzLetter w u).1 m = u) :
    bfzSuccessor w u = m.natAdd r := by
  rw [← hu, ← hc]
  exact bfzSuccessor_bfzLastOccurrenceBefore w m

/-- Every exchangeable position has a genuine (non-terminal) successor. -/
theorem bfzSuccessor_ne_top_of_isBfzExchangeable {w : List (Fin r × Bool)}
    {k : Fin (r + w.length)} (hk : IsBfzExchangeable w k) :
    bfzSuccessor w k ≠ ⊤ :=
  fun h ↦ not_isBfzExchangeable_of_bfzSuccessor_eq_top w h hk

end List
