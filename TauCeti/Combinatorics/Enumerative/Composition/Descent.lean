/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Fin.Tuple.Standardize

/-!
# Recognizing and cutting descent compositions

The composition `Composition.ofDescentSet n D` of `n` with a given set `D` of descent positions is
recognized by its interior boundaries (`Composition.ofDescentSet_eq_iff`). For `0 < n`, no descents
give the composition `(n)` (`Composition.ofDescentSet_empty`). For every `n`, all the descents
`0, …, n - 2` give `(1, …, 1)` (`Composition.ofDescentSet_range`).

## Descent compositions of words

Let `w : Fin n → L` be a word in letters with a decidable relation `<`. Its descent composition
`ofDescentSet n (descentSet w)` is `c` exactly when `w` strictly descends from a position to the
next exactly when they lie in different blocks of `c`
(`Composition.ofDescentSet_descentSet_eq_iff`), that is, exactly when the second position is a
boundary of `c` (`Composition.ofDescentSet_descentSet_eq_iff_mem_boundaries`). A composition `β`
refines it exactly when the descents of `w`, counted from `1`, are among the boundaries of `β` other
than `0` and `n` (`Composition.descentSubset_subset_erase_boundaries_iff`).

If the letters are linearly ordered, `β` refines the descent composition of `w` exactly when `w`
weakly increases between adjacent positions in the same block of `β`
(`Composition.boundaries_ofDescentSet_descentSet_subset_iff`), and exactly when `w` weakly increases
within each block of `β` (`Composition.ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le`).

Every composition of `n` is the descent composition of a permutation of `Fin n`
(`Composition.exists_perm_ofDescentSet_descentSet_eq`).
Every subset of `{1, …, n - 1}` is the set of boundaries other than `0` and `n` of a composition
(`Composition.exists_erase_boundaries_eq`).

A nonempty word over a linear order has descent composition `(n)` exactly when it is weakly
increasing (`Composition.ofDescentSet_descentSet_eq_single_iff`). If adjacent letters are
distinct, this is equivalent to strict increase
(`Composition.ofDescentSet_descentSet_eq_single_iff_strictMono_of_adjacent_ne`).

At a cut after `m` letters, `Composition.restrictLeft_ofDescentSet` keeps the descent positions
internal to the prefix, while `Composition.restrictRight_ofDescentSet` shifts those internal to
the suffix back by `m`. For a word, these restrictions give the descent compositions of its
prefix and suffix, whether or not the cut is a descent
(`Composition.restrictLeft_ofDescentSet_descentSet` and
`Composition.restrictRight_ofDescentSet_descentSet`).

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.1.
-/

public section

namespace Composition

variable {n : ℕ} {τ : Type*} [LinearOrder τ]

/-- **Recognizing a descent composition**: `ofDescentSet n D` is `c` exactly when the interior
boundaries `k = i + 1` of `c` are those with `i ∈ D`. For a concrete composition this is a finite
check. -/
theorem ofDescentSet_eq_iff {D : Finset ℕ} {c : Composition n} :
    ofDescentSet n D = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → ((i : ℕ) ∈ D ↔ k.castSucc ∈ c.boundaries) := by
  refine ⟨?_, fun h => eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => ?_⟩
  · rintro rfl i k hik
    exact (castSucc_mem_boundaries_ofDescentSet hik).symm
  · rw [castSucc_mem_boundaries_ofDescentSet hik, h i k hik]

/-- The composition of a positive `n` with no descents is `(n)`. -/
@[simp]
theorem ofDescentSet_empty (h : 0 < n) : ofDescentSet n ∅ = single n h :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    have := k.isLt
    simp only [boundaries_single, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, Fin.val_last, false_iff]
    omega

/-- The composition of `n` with all the descents `0, …, n - 2` is `(1, …, 1)`. -/
@[simp]
theorem ofDescentSet_range (n : ℕ) : ofDescentSet n (Finset.range (n - 1)) = ones n :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    simp only [boundaries_ones, Finset.mem_range, Finset.mem_univ, iff_true]
    omega

/-- **The descent composition of a word, by its boundaries**: `ofDescentSet n (descentSet w)` is `c`
exactly when, for adjacent positions `i` and `k = i + 1`, `w` strictly descends from `i` to `k`
exactly when `k` is a boundary of `c`. For a concrete word and composition the right-hand side can
be checked by `decide`, unlike the one of `Composition.ofDescentSet_descentSet_eq_iff`, which
compares block indices. -/
theorem ofDescentSet_descentSet_eq_iff_mem_boundaries {L : Type*} [LT L] [DecidableLT L]
    {c : Composition n} {w : Fin n → L} :
    ofDescentSet n (TauCeti.descentSet w) = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → (w k < w i ↔ k.castSucc ∈ c.boundaries) :=
  ofDescentSet_eq_iff.trans <| forall₃_congr fun _ _ hik => by
    rw [TauCeti.mem_descentSet_iff_lt hik]

/-- The **descent composition** `ofDescentSet n (descentSet w)` of a word `w : Fin n → L` is `c`
exactly when, for adjacent positions `i` and `k = i + 1`, `w` strictly descends from `i` to `k`
exactly when `i` and `k` lie in different blocks of `c`. -/
theorem ofDescentSet_descentSet_eq_iff {L : Type*} [LT L] [DecidableLT L]
    {c : Composition n} {w : Fin n → L} :
    ofDescentSet n (TauCeti.descentSet w) = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → (w k < w i ↔ c.index i < c.index k) :=
  ofDescentSet_descentSet_eq_iff_mem_boundaries.trans <| forall₃_congr fun _ _ hik => by
    rw [c.index_lt_index_iff_castSucc_mem_boundaries hik]

/-- A composition `β` refines the descent composition of a word `w` exactly when `w` weakly
increases between adjacent positions in the same block of `β`. -/
theorem boundaries_ofDescentSet_descentSet_subset_iff {β : Composition n} {w : Fin n → τ} :
    (ofDescentSet n (TauCeti.descentSet w)).boundaries ⊆ β.boundaries ↔
      ∀ t t' : Fin n, (t' : ℕ) = t + 1 → β.index t = β.index t' → w t ≤ w t' := by
  rw [boundaries_subset_boundaries_iff]
  refine forall₂_congr fun i k => forall_congr' fun hik => ?_
  rw [castSucc_mem_boundaries_ofDescentSet hik, TauCeti.mem_descentSet_iff_lt hik,
    ← β.index_lt_index_iff_castSucc_mem_boundaries hik,
    (β.index_mono (Fin.le_def.mpr (by omega))).lt_iff_ne, ← not_lt]
  exact imp_not_comm

/-- The boundaries of `ofDescentSet n D` other than `0` and `n` are the positions of `D`, counted
from `1`, that lie in `{1, …, n - 1}`. -/
theorem erase_boundaries_ofDescentSet (n : ℕ) (D : Finset ℕ) :
    (((ofDescentSet n D).boundaries.map Fin.valEmbedding).erase 0).erase n =
      {s ∈ Finset.Icc 1 (n - 1) | s - 1 ∈ D} := by
  ext s
  simp only [Finset.mem_erase, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hn, h0, j, hj, rfl⟩
    have hjn : (j : ℕ) < n := by omega
    exact ⟨by omega, (castSucc_mem_boundaries_ofDescentSet (i := ⟨j - 1, by omega⟩)
      (k := ⟨j, hjn⟩) (by simp; omega)).1 hj⟩
  · rintro ⟨hs, hD⟩
    exact ⟨by omega, by omega, _, (castSucc_mem_boundaries_ofDescentSet (i := ⟨s - 1, by omega⟩)
      (k := ⟨s, by omega⟩) (by simp; omega)).2 hD, rfl⟩

/-- Every subset of `{1, …, n - 1}` is the set of boundaries other than `0` and `n` of a composition
of `n`. -/
theorem exists_erase_boundaries_eq {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    ∃ c : Composition n, ((c.boundaries.map Fin.valEmbedding).erase 0).erase n = S :=
  ⟨ofDescentSet n (S.image (· - 1)), by rw [erase_boundaries_ofDescentSet]; grind⟩

/-- The boundaries of the descent composition of a word, other than `0` and `n`, are the descents of
the word, counted from `1`. -/
theorem erase_boundaries_ofDescentSet_descentSet {L : Type*} [LT L] [DecidableLT L]
    (w : Fin n → L) :
    (((ofDescentSet n (TauCeti.descentSet w)).boundaries.map Fin.valEmbedding).erase 0).erase n =
      TauCeti.descentSubset w := by
  rw [erase_boundaries_ofDescentSet]
  ext s
  have := TauCeti.descentSubset_subset_Icc w
  grind [TauCeti.mem_descentSubset]

/-- The descents of a word, counted from `1`, are among the boundaries of a composition `c` other
than `0` and `n` exactly when `c` refines the descent composition of the word. -/
theorem descentSubset_subset_erase_boundaries_iff {L : Type*} [LT L] [DecidableLT L]
    (c : Composition n) {w : Fin n → L} :
    TauCeti.descentSubset w ⊆ ((c.boundaries.map Fin.valEmbedding).erase 0).erase n ↔
      (ofDescentSet n (TauCeti.descentSet w)).boundaries ⊆ c.boundaries := by
  have hmem (s : ℕ) : s ∈ ((c.boundaries.map Fin.valEmbedding).erase 0).erase n ↔
      s ≠ n ∧ s ≠ 0 ∧ ∃ j ∈ c.boundaries, (j : ℕ) = s := by
    simp only [Finset.mem_erase, Finset.mem_map, Fin.valEmbedding_apply]
  rw [boundaries_subset_boundaries_iff]
  refine ⟨fun h i k hik hk ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [castSucc_mem_boundaries_ofDescentSet hik, ← TauCeti.add_one_mem_descentSubset, ← hik] at hk
    obtain ⟨-, -, j, hj, hjk⟩ := (hmem k).1 (h hk)
    rwa [← Fin.ext (a := j) (b := k.castSucc) hjk]
  · obtain ⟨i, hi, rfl⟩ := TauCeti.mem_descentSubset.1 hs
    have hin := TauCeti.lt_of_mem_descentSet hi
    exact (hmem _).2 ⟨hin.ne, i.succ_ne_zero, _, h ⟨i, by omega⟩ ⟨i + 1, hin⟩ rfl
      ((castSucc_mem_boundaries_ofDescentSet (i := ⟨i, by omega⟩) rfl).2 hi), rfl⟩

/-- **Every composition is a descent composition**: for every composition `α` of `n` there is a
permutation of `Fin n` whose descents are the positions at the ends of the blocks of `α`, other than
the last one. -/
theorem exists_perm_ofDescentSet_descentSet_eq (α : Composition n) :
    ∃ u : Equiv.Perm (Fin n), ofDescentSet n (TauCeti.descentSet u) = α := by
  -- The permutation ranks the positions with the blocks listed from the last one to the first one,
  -- and the positions in each block in increasing order.
  refine ⟨Tuple.standardize (OrderDual.toDual ∘ α.index),
    ofDescentSet_descentSet_eq_iff.mpr fun i k hik => ?_⟩
  have hlt : i < k := Fin.lt_def.mpr (by omega)
  simp [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex, hlt.not_gt]

/-- A nonempty word has one descent-composition block exactly
when it is weakly increasing. -/
theorem ofDescentSet_descentSet_eq_single_iff {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hn : 0 < n) :
    ofDescentSet n (TauCeti.descentSet u) = single n hn ↔ Monotone u := by
  have hsub : (single n hn).boundaries ⊆ (ofDescentSet n (TauCeti.descentSet u)).boundaries := by
    simp [Finset.subset_iff, boundaries_single, zero_mem_boundaries, last_mem_boundaries]
  rw [← boundaries_injective.eq_iff, Finset.Subset.antisymm_iff, and_iff_left hsub,
    (single n hn).ofDescentSet_boundaries_subset_iff_forall_index_eq_imp_le]
  have : Subsingleton (Fin (single n hn).length) := by rw [single_length]; infer_instance
  exact ⟨fun hs _ _ hij ↦ hs hij (Subsingleton.elim _ _), fun hs _ _ hij _ ↦ hs hij⟩

/-- A nonempty word with distinct neighbors has one descent-composition block exactly
when it is strictly increasing. -/
theorem ofDescentSet_descentSet_eq_single_iff_strictMono_of_adjacent_ne
    {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hn : 0 < n) (hu : ∀ ⦃i j : Fin n⦄, (j : ℕ) = i + 1 → u i ≠ u j) :
    ofDescentSet n (TauCeti.descentSet u) = single n hn ↔ StrictMono u := by
  rw [ofDescentSet_descentSet_eq_single_iff]
  refine ⟨fun hm ↦ ?_, StrictMono.monotone⟩
  obtain _ | n := n
  · omega
  exact Fin.strictMono_iff_lt_succ.mpr fun i ↦
    lt_of_le_of_ne (hm i.castSucc_lt_succ.le) (hu rfl)

variable {m : ℕ}

/-- The left restriction keeps the positions interior to the prefix. -/
theorem restrictLeft_ofDescentSet (D : Finset ℕ) :
    restrictLeft (ofDescentSet (m + n) D) = ofDescentSet m D := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [mem_boundaries_restrictLeft_iff, or_iff_right (by rw [Fin.val_castSucc]; exact j.isLt.ne)]
  have he : (⟨j.castSucc, by omega⟩ : Fin (m + n + 1)) = (j.castAdd n).castSucc := by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_castAdd]
  rw [he]
  exact (castSucc_mem_boundaries_ofDescentSet (i := i.castAdd n) (k := j.castAdd n)
    (by simp only [Fin.val_castAdd, hij])).symm

/-- The right restriction shifts suffix positions back by the length of the prefix. -/
theorem restrictRight_ofDescentSet (D : Finset ℕ) :
    restrictRight (ofDescentSet (m + n) D) =
      ofDescentSet n (D.preimage (m + ·) (add_right_injective m).injOn) := by
  symm
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [Finset.mem_preimage, mem_boundaries_restrictRight_iff,
    or_iff_right (by simp [hij] : (j.castSucc : ℕ) ≠ 0)]
  have he : (⟨m + j.castSucc, by omega⟩ : Fin (m + n + 1)) = (Fin.natAdd m j).castSucc := by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_natAdd]
  rw [he]
  exact (castSucc_mem_boundaries_ofDescentSet (i := Fin.natAdd m i) (k := Fin.natAdd m j)
    (by simp [hij, add_assoc])).symm

variable {L : Type*} [LT L] [DecidableLT L]

/-- Cutting a word's descent composition on the left retains the descents of its prefix. -/
@[simp] theorem restrictLeft_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictLeft (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet m (TauCeti.descentSet (u ∘ Fin.castAdd n)) := by
  rw [restrictLeft_ofDescentSet]
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [castSucc_mem_boundaries_ofDescentSet hij, TauCeti.mem_descentSet_comp_castAdd,
    and_iff_right (by omega)]

/-- Cutting a word's descent composition on the right retains the descents of its suffix. -/
@[simp] theorem restrictRight_ofDescentSet_descentSet (u : Fin (m + n) → L) :
    restrictRight (ofDescentSet (m + n) (TauCeti.descentSet u)) =
      ofDescentSet n (TauCeti.descentSet (u ∘ Fin.natAdd m)) := by
  rw [restrictRight_ofDescentSet]
  refine ofDescentSet_eq_iff.mpr fun i j hij ↦ ?_
  rw [castSucc_mem_boundaries_ofDescentSet hij, Finset.mem_preimage,
    TauCeti.mem_descentSet_comp_natAdd]

end Composition
