/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Infix
public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# The Robinson--Schensted correspondence for words

Inserting the letters of a word `w = w₁ w₂ ⋯ wₙ` one after another into the empty tableau by
Schensted row insertion gives its **insertion tableau** `P(w) = (⋯((∅ ← w₁) ← w₂) ⋯) ← wₙ`.
Recording, for each `k`, the row `rₖ` in which the insertion of `wₖ` adds its new cell gives its
**recording word** `r₁ r₂ ⋯ rₙ`. The recording word is the row-by-row record of the usual
recording tableau `Q(w)`, the standard tableau with the entry `k` in the cell added at step `k`:
a standard tableau is determined by the row of each of its entries, and the words arising this
way from standard tableaux of shape `λ` are exactly the lattice words in which each letter `i`
occurs `λᵢ` times.

The **Robinson--Schensted correspondence** `TauCeti.robinsonSchenstedEquiv` says that
`w ↦ (P(w), r(w))` is a bijection from words onto the pairs of a semistandard tableau `P` and a
lattice word `r` such that row `i` of `P` has as many cells as `r` has letters `i`. Injectivity and
surjectivity both follow, one letter at a time, from the fact that a single row insertion is a
bijection onto tableaux with a chosen corner (`TauCeti.rowInsertEquiv`). For a word without
repeated letters, such as a permutation in one-line notation, the insertion tableau has distinct
entries (`TauCeti.flatten_robinsonSchensted_fst_perm`); this is the case underlying the classical
bijection between permutations and pairs of standard tableaux of the same shape.

## Main definitions

* `List.IsLatticeWord`: a lattice word, in which every prefix contains each letter `i` at least as
  often as `i + 1`; a weakly increasing word is one as soon as the word itself satisfies these
  inequalities (`List.isLatticeWord_of_pairwise_le`).
* `TauCeti.robinsonSchensted`: the insertion tableau and the recording word of a word.
* `TauCeti.robinsonSchenstedEquiv`: the Robinson--Schensted correspondence, as a bijection.

## Main statements

* `TauCeti.headD_robinsonSchensted_append_singleton_fst`: the first row of the insertion tableau
  after appending a letter to the word.
* `TauCeti.flatten_robinsonSchensted_fst_perm`: the insertion tableau has the letters of the word.
* `TauCeti.exists_robinsonSchensted_filter_le_fst_eq_appendToRow`: raising a bound on the letters
  past a letter that occurs once puts this letter at the end of a row of the insertion tableau.
* `TauCeti.length_getD_robinsonSchensted_fst`: the shape of the insertion tableau is the content of
  the recording word.
* `TauCeti.isLatticeWord_robinsonSchensted_snd`: the recording word is a lattice word.
* `List.isLatticeWord_map_sub_filter_iff`: the lattice condition on the letters `i` and `i + 1`
  alone, in terms of the subword formed by these letters.
* `TauCeti.robinsonSchensted_injective` and `TauCeti.exists_robinsonSchensted_eq_iff`: the
  correspondence is injective, and its image is described by the three properties above.
* `TauCeti.robinsonSchensted_map`: the correspondence commutes with a monotone relabelling of the
  letters, as long as the letters of each fibre occur in weakly increasing order in the word. For a
  strictly monotone relabelling there is no condition
  (`TauCeti.robinsonSchensted_map_of_strictMono`).

## References

* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 4.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.1 and 3.3.
* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961).
-/

public section

namespace List

/-- A **lattice word** (also called a Yamanouchi word or a ballot sequence) is a word in the
letters `0, 1, 2, …` every prefix of which contains the letter `i` at least as often as the
letter `i + 1`. -/
def IsLatticeWord (r : List ℕ) : Prop :=
  ∀ p, p <+: r → ∀ i, p.count (i + 1) ≤ p.count i

/-- Unfolds `List.IsLatticeWord`. -/
theorem isLatticeWord_iff {r : List ℕ} :
    r.IsLatticeWord ↔ ∀ p, p <+: r → ∀ i, p.count (i + 1) ≤ p.count i :=
  Iff.rfl

/-- Being a lattice word is decidable: in each of the finitely many prefixes only the letters that
occur have to be compared with the letters before them. -/
instance : DecidablePred IsLatticeWord := fun r =>
  decidable_of_iff (∀ p ∈ r.inits, ∀ k ∈ p, p.count k ≤ p.count (k - 1)) <| by
    simp only [isLatticeWord_iff, mem_inits]
    refine forall₂_congr fun p _ => ⟨fun h i => ?_, fun h k _ => ?_⟩
    · -- a letter `i + 1` that does not occur occurs at most as often as `i`
      by_cases hi : i + 1 ∈ p
      · exact h _ hi
      · simp [count_eq_zero_of_not_mem hi]
    · cases k with
      | zero => exact le_rfl
      | succ i => exact h i

/-- The empty word is a lattice word. -/
@[simp]
theorem isLatticeWord_nil : IsLatticeWord [] := by
  intro p hp i
  simp [prefix_nil.mp hp]

/-- A prefix of a lattice word is a lattice word. -/
theorem IsLatticeWord.of_prefix {r s : List ℕ} (h : r.IsLatticeWord) (hs : s <+: r) :
    s.IsLatticeWord :=
  fun p hp => h p (hp.trans hs)

/-- A lattice word contains each letter `i` at least as often as the letter `i + 1`. -/
theorem IsLatticeWord.count_succ_le {r : List ℕ} (h : r.IsLatticeWord) (i : ℕ) :
    r.count (i + 1) ≤ r.count i :=
  h r (prefix_refl r) i

/-- In a lattice word the number of letters `i` weakly decreases with `i`. -/
theorem IsLatticeWord.antitone_count {r : List ℕ} (h : r.IsLatticeWord) :
    Antitone fun i => r.count i :=
  antitone_nat_of_succ_le h.count_succ_le

/-- A weakly increasing word is a lattice word as soon as it contains each letter `i` at least as
often as the letter `i + 1`: a prefix that already contains an `i + 1` contains every `i` of the
word. -/
theorem isLatticeWord_of_pairwise_le {r : List ℕ} (hr : r.Pairwise (· ≤ ·))
    (hc : ∀ i, r.count (i + 1) ≤ r.count i) : r.IsLatticeWord := by
  rintro p ⟨s, rfl⟩ i
  by_cases hp : i + 1 ∈ p
  · have hs : i ∉ s := fun hi => by
      have := (pairwise_append.mp hr).2.2 _ hp _ hi
      omega
    have := hc i
    rw [count_append, count_append, count_eq_zero_of_not_mem hs] at this
    omega
  · rw [count_eq_zero_of_not_mem hp]
    exact Nat.zero_le _

/-- A word ending in the letter `k` is a lattice word exactly when the rest of it is a lattice
word which, if `k = i + 1`, contains `k` strictly fewer times than `i`. -/
theorem isLatticeWord_append_singleton {r : List ℕ} {k : ℕ} :
    (r ++ [k]).IsLatticeWord ↔
      r.IsLatticeWord ∧ ∀ i, k = i + 1 → r.count (i + 1) < r.count i := by
  constructor
  · intro h
    refine ⟨h.of_prefix (prefix_append r [k]), fun i hk => ?_⟩
    have := h.count_succ_le i
    simp only [count_append, count_singleton, beq_iff_eq] at this
    split_ifs at this <;> omega
  · rintro ⟨h, hk⟩ p hp i
    rcases prefix_concat_iff.mp hp with rfl | hp
    · have := h.count_succ_le i
      simp only [count_append, count_singleton, beq_iff_eq]
      by_cases hki : k = i + 1
      · have := hk i hki
        split_ifs <;> omega
      · split_ifs <;> omega
    · exact h p hp i

/-- Whether a word is a lattice word depends on a prefix `p` only through the letters of `p`, with
multiplicity, and through whether `p` is a lattice word. -/
theorem Perm.isLatticeWord_append_congr_left {p q : List ℕ} (hpq : p.Perm q)
    (h : p.IsLatticeWord ↔ q.IsLatticeWord) (r : List ℕ) :
    (p ++ r).IsLatticeWord ↔ (q ++ r).IsLatticeWord := by
  induction r using reverseRecOn with
  | nil => simpa using h
  | append_singleton r k ih =>
    simp only [← append_assoc, isLatticeWord_append_singleton, ih, count_append, hpq.count_eq]

/-- The reverse of a word starting with the letter `x` is a lattice word exactly when the reverse of
the rest of it is a lattice word which, if `x = i + 1`, contains `x` strictly fewer times than
`i`. -/
theorem isLatticeWord_reverse_cons {x : ℕ} {s : List ℕ} :
    (x :: s).reverse.IsLatticeWord ↔
      s.reverse.IsLatticeWord ∧ ∀ i, x = i + 1 → s.count (i + 1) < s.count i := by
  simp only [reverse_cons, isLatticeWord_append_singleton, count_reverse]

/-- **The lattice condition on two consecutive letters**: every prefix of a word contains `i` at
least as often as `i + 1` exactly when the letters `i` and `i + 1` of the word, renamed `0` and `1`,
form a lattice word. -/
theorem isLatticeWord_map_sub_filter_iff {r : List ℕ} {i : ℕ} :
    ((r.filter (· ∈ Set.Ico i (i + 2))).map (· - i)).IsLatticeWord ↔
      ∀ p, p <+: r → p.count (i + 1) ≤ p.count i := by
  have hcount (s : List ℕ) (j : ℕ) :
      ((s.filter (· ∈ Set.Ico i (i + 2))).map (· - i)).count j =
        if j < 2 then s.count (i + j) else 0 := by
    induction s with
    | nil => simp
    | cons a s ih => grind
  simp only [isLatticeWord_iff, prefix_map_iff, prefix_filter_iff, forall_exists_index, and_imp]
  constructor
  · intro h p hp
    have := h _ _ p hp rfl rfl 0
    rw [hcount, hcount] at this
    simpa using this
  · rintro h _ _ p hp rfl rfl j
    have := h p hp
    grind

end List

namespace TauCeti

open List

variable {α : Type*} [LinearOrder α]

/-- The **Robinson--Schensted correspondence** of a word `w₁ w₂ ⋯ wₙ`: the rows of its insertion
tableau `(⋯((∅ ← w₁) ← w₂) ⋯) ← wₙ`, together with its recording word, whose `k`-th letter is the
row in which the insertion of `wₖ` adds its new cell. -/
def robinsonSchensted (w : List α) : List (List α) × List ℕ :=
  w.foldl (fun p x => (rowInsert x p.1, p.2 ++ [rowInsertIndex x p.1])) ([], [])

/-- The empty word has the empty tableau and the empty recording word. -/
@[simp]
theorem robinsonSchensted_nil : robinsonSchensted ([] : List α) = ([], []) := (rfl)

/-- Appending a letter `x` to a word inserts `x` into its insertion tableau, and appends to its
recording word the row of the new cell. -/
@[simp]
theorem robinsonSchensted_append_singleton (w : List α) (x : α) :
    robinsonSchensted (w ++ [x]) =
      (rowInsert x (robinsonSchensted w).1,
        (robinsonSchensted w).2 ++ [rowInsertIndex x (robinsonSchensted w).1]) := by
  simp [robinsonSchensted]

/-- The insertion tableau of `u ++ v` is obtained by inserting the letters of `v` one after another
into the insertion tableau of `u`. -/
theorem robinsonSchensted_append_fst (u v : List α) :
    (robinsonSchensted (u ++ v)).1 =
      v.foldl (fun T x => rowInsert x T) (robinsonSchensted u).1 := by
  rw [robinsonSchensted, foldl_append, ← robinsonSchensted]
  exact (foldl_hom Prod.fst fun _ _ => rfl).symm

/-- The insertion tableau of a word is a tableau. -/
theorem isTableauRows_robinsonSchensted_fst (w : List α) :
    (robinsonSchensted w).1.IsTableauRows := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih => simpa using ih.rowInsert x

/-- Appending a letter `x` to a word replaces the entry of the first row in column `c` by `x`, or
adds `x` in that column at the end of the row, where `c` is the number of entries of the row
at most `x`. -/
theorem headD_robinsonSchensted_append_singleton_fst (w : List α) (x : α) :
    (robinsonSchensted (w ++ [x])).1.headD [] =
      ((robinsonSchensted w).1.headD []).take
          (((robinsonSchensted w).1.headD []).countP (· ≤ x)) ++
        x :: ((robinsonSchensted w).1.headD []).drop
          (((robinsonSchensted w).1.headD []).countP (· ≤ x) + 1) := by
  rw [robinsonSchensted_append_singleton, headD_rowInsert,
    rowBump_of_sortedLE x (isTableauRows_robinsonSchensted_fst w).sortedLE_headD]

/-- **The insertion tableau has the letters of the word.** -/
theorem flatten_robinsonSchensted_fst_perm (w : List α) :
    (robinsonSchensted w).1.flatten.Perm w := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [robinsonSchensted_append_singleton]
    exact (flatten_rowInsert_perm x _).trans ((ih.cons x).trans (perm_append_singleton x w).symm)

/-- The insertion tableau of the letters of a word less than `k` has entries less than `k`. -/
theorem lt_of_mem_flatten_robinsonSchensted_filter_lt {w : List α} {k z : α}
    (hz : z ∈ (robinsonSchensted (w.filter (· < k))).1.flatten) : z < k := by
  simpa using (mem_filter.mp ((flatten_robinsonSchensted_fst_perm _).mem_iff.mp hz)).2

/-- The first row of the insertion tableau of the letters of a word less than `k` has entries at
most `k`, so that inserting `k` appends it to this row. -/
theorem le_of_mem_headD_robinsonSchensted_filter_lt {w : List α} {k z : α}
    (hz : z ∈ (robinsonSchensted (w.filter (· < k))).1.headD []) : z ≤ k := by
  rw [headD_eq_getD] at hz
  exact (lt_of_mem_flatten_robinsonSchensted_filter_lt (mem_flatten_of_mem_getD hz)).le

/-- **Raising the bound past a letter.** Let `k` be a letter that occurs once in a word `w`. Then
the insertion tableau of the letters of `w` at most `k` arises from that of the letters less than
`k` by putting `k` at the end of some row, possibly a new last one. -/
theorem exists_robinsonSchensted_filter_le_fst_eq_appendToRow {w : List α} {k : α}
    (hk : w.count k = 1) :
    ∃ s ≤ (robinsonSchensted (w.filter (· < k))).1.length,
      (robinsonSchensted (w.filter (· ≤ k))).1 =
        appendToRow k s (robinsonSchensted (w.filter (· < k))).1 := by
  induction w using reverseRecOn with
  | nil => simp at hk
  | append_singleton w x ih =>
    rcases lt_trichotomy x k with hxk | rfl | hxk
    · obtain ⟨s, hs, heq⟩ := ih (by simpa [count_append, count_singleton, hxk.ne] using hk)
      refine ⟨if rowInsertIndex x (robinsonSchensted (w.filter (· < k))).1 = s then s + 1 else s,
        ?_, ?_⟩ <;>
        simp only [filter_append, hxk, hxk.le, decide_true, filter_cons_of_pos, filter_nil,
          robinsonSchensted_append_singleton]
      · exact le_length_rowInsert x hs
      · rw [heq, rowInsert_appendToRow hxk fun _ => lt_of_mem_flatten_robinsonSchensted_filter_lt]
    · have hx : x ∉ w := by simpa [count_append, count_eq_zero] using hk
      have hfilter : w.filter (· ≤ x) = w.filter (· < x) := filter_congr fun a ha => by grind
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [filter_append, le_refl, lt_irrefl, decide_true, decide_false, filter_cons_of_pos,
        filter_cons_of_neg, filter_nil, append_nil, robinsonSchensted_append_singleton, hfilter,
        Bool.false_eq_true, not_false_eq_true]
      exact rowInsert_of_forall_le fun _ => le_of_mem_headD_robinsonSchensted_filter_lt
    · simpa [hxk.not_ge, hxk.not_gt] using
        ih (by simpa [count_append, count_singleton, hxk.ne'] using hk)

/-- The recording word has one letter for each letter of the word. -/
@[simp]
theorem length_robinsonSchensted_snd (w : List α) :
    (robinsonSchensted w).2.length = w.length := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih => simp [ih]

/-- The recording word of a word extends the recording word of each of its prefixes. -/
theorem robinsonSchensted_snd_prefix_append (u v : List α) :
    (robinsonSchensted u).2 <+: (robinsonSchensted (u ++ v)).2 := by
  induction v using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← append_assoc, robinsonSchensted_append_singleton]
    exact ih.trans (prefix_append _ _)

/-- The recording word of the first `i` letters of a word consists of the first `i` letters of its
recording word. -/
theorem _root_.List.robinsonSchensted_take_snd (w : List α) (i : ℕ) :
    (robinsonSchensted (w.take i)).2 = (robinsonSchensted w).2.take i := by
  have h := robinsonSchensted_snd_prefix_append (w.take i) (w.drop i)
  rw [take_append_drop, prefix_iff_eq_take] at h
  rwa [length_robinsonSchensted_snd, length_take, ← take_take,
    take_of_length_le (length_robinsonSchensted_snd _).le] at h

/-- The `i`-th letter of the recording word is the row of the new cell when the `i`-th letter
is inserted into the insertion tableau of the preceding letters. -/
theorem getElem_robinsonSchensted_snd (w : List α) (i : ℕ)
    (hi : i < (robinsonSchensted w).2.length) :
    (robinsonSchensted w).2[i] =
      rowInsertIndex (w[i]'(by simpa using hi)) (robinsonSchensted (w.take i)).1 := by
  have hiw : i < w.length := by simpa using hi
  have hw : w = w.take i ++ [w[i]] ++ w.drop (i + 1) := by simp
  have hpre := robinsonSchensted_snd_prefix_append (w.take i ++ [w[i]]) (w.drop (i + 1))
  rw [← hw, robinsonSchensted_append_singleton] at hpre
  rw [← hpre.getElem (by simp [hiw.le])]
  simp [hiw.le]

/-- **The shape of the insertion tableau is the content of the recording word**: row `i` of the
insertion tableau has as many cells as the recording word has letters `i`. -/
theorem length_getD_robinsonSchensted_fst (w : List α) (i : ℕ) :
    ((robinsonSchensted w).1.getD i []).length = (robinsonSchensted w).2.count i := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    simp only [robinsonSchensted_append_singleton, length_getD_rowInsert, ih, count_append,
      count_singleton, beq_iff_eq]
    split_ifs <;> omega

/-- **The recording word is a lattice word.** -/
theorem isLatticeWord_robinsonSchensted_snd (w : List α) :
    (robinsonSchensted w).2.IsLatticeWord := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [robinsonSchensted_append_singleton, isLatticeWord_append_singleton]
    refine ⟨ih, fun i hi => ?_⟩
    rw [← length_getD_robinsonSchensted_fst, ← length_getD_robinsonSchensted_fst]
    exact length_getD_succ_lt_of_rowInsertIndex_eq_succ (isTableauRows_robinsonSchensted_fst w) hi

section Map

variable {β : Type*} {f : α → β}

/-- If the letters of each fibre of a monotone map `f` occur in weakly increasing order in a word,
then within each fibre of `f` the entries of the lower rows of its insertion tableau are at most
those of the higher rows. -/
theorem pairwise_robinsonSchensted_fst [PartialOrder β] (hf : Monotone f) {w : List α}
    (hw : w.Pairwise fun a b => f a = f b → a ≤ b) :
    (robinsonSchensted w).1.Pairwise fun upper lower =>
      ∀ a ∈ lower, ∀ b ∈ upper, f a = f b → a ≤ b := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [pairwise_append] at hw
    rw [robinsonSchensted_append_singleton]
    exact pairwise_rowInsert hf (isTableauRows_robinsonSchensted_fst w).sortedLE (ih hw.1)
      fun row hrow a ha => hw.2.2 a ((flatten_robinsonSchensted_fst_perm w).subset
        (mem_flatten_of_mem hrow ha)) x (mem_singleton_self x)

/-- **The Robinson--Schensted correspondence commutes with a monotone relabelling** `f` of the
letters, as long as the letters of each fibre of `f` occur in weakly increasing order in the word:
the insertion tableau of `f(w)` is `f` applied to the insertion tableau of `w`, and the recording
words agree. With `w` the standardization of a word, this reduces words with repeated letters to
words of distinct letters. -/
theorem robinsonSchensted_map [LinearOrder β] (hf : Monotone f) {w : List α}
    (hw : w.Pairwise fun a b => f a = f b → a ≤ b) :
    robinsonSchensted (w.map f) =
      ((robinsonSchensted w).1.map (map f), (robinsonSchensted w).2) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [pairwise_append] at hw
    obtain ⟨hins, hidx⟩ := rowInsert_map hf (pairwise_robinsonSchensted_fst hf hw.1)
      fun row hrow a ha => hw.2.2 a ((flatten_robinsonSchensted_fst_perm w).subset
        (mem_flatten_of_mem hrow ha)) x (mem_singleton_self x)
    rw [map_append, map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, ih hw.1, hins, hidx]

/-- The Robinson--Schensted correspondence commutes with a strictly monotone relabelling `f` of the
letters: the insertion tableau of `f(w)` is `f` applied to the insertion tableau of `w`, and the
recording words agree. -/
theorem robinsonSchensted_map_of_strictMono [LinearOrder β] (hf : StrictMono f) (w : List α) :
    robinsonSchensted (w.map f) =
      ((robinsonSchensted w).1.map (map f), (robinsonSchensted w).2) :=
  robinsonSchensted_map hf.monotone (pairwise_of_forall fun _ _ h => (hf.injective h).le)

end Map

/-- **The Robinson--Schensted correspondence is injective**: a word is determined by its
insertion tableau and its recording word. -/
theorem robinsonSchensted_injective : Function.Injective (robinsonSchensted (α := α)) := by
  intro w v h
  induction w using reverseRecOn generalizing v with
  | nil =>
    have := congrArg (fun p => p.2.length) h
    simp only [robinsonSchensted_nil, length_nil, length_robinsonSchensted_snd] at this
    exact (length_eq_zero_iff.mp this.symm).symm
  | append_singleton w x ih =>
    obtain rfl | ⟨v, y, rfl⟩ := v.eq_nil_or_concat'
    · have := congrArg (fun p => p.2.length) h
      simp at this
    simp only [robinsonSchensted_append_singleton, Prod.mk.injEq, append_singleton_inj] at h
    obtain ⟨hins, hrec, hidx⟩ := h
    -- A single row insertion is injective, so the last letters and the earlier tableaux agree.
    have := rowInsertEquiv.injective (a₁ := (⟨_, isTableauRows_robinsonSchensted_fst w⟩, x))
      (a₂ := (⟨_, isTableauRows_robinsonSchensted_fst v⟩, y))
      (Subtype.ext (by simp [hins, hidx]))
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    rw [ih (Prod.ext this.1 hrec), this.2]

/-- **The image of the Robinson--Schensted correspondence**: a pair of a list of rows and a word
of row indices consists of the insertion tableau and the recording word of some word exactly when
the rows form a tableau, the word is a lattice word, and row `i` has as many cells as the word has
letters `i`. -/
theorem exists_robinsonSchensted_eq_iff {p : List (List α) × List ℕ} :
    (∃ w, robinsonSchensted w = p) ↔
      p.1.IsTableauRows ∧ p.2.IsLatticeWord ∧ ∀ i, (p.1.getD i []).length = p.2.count i := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨isTableauRows_robinsonSchensted_fst w, isLatticeWord_robinsonSchensted_snd w,
      length_getD_robinsonSchensted_fst w⟩
  obtain ⟨P, r⟩ := p
  rintro ⟨hP, hr, hshape⟩
  induction r using reverseRecOn generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨[], rfl⟩
    | cons row rows =>
      have := hshape 0
      simp only [getD_cons_zero, count_nil, length_eq_zero_iff] at this
      exact absurd this (isTableauRows_cons.mp hP).1
  | append_singleton r k ih =>
    obtain ⟨hr', _⟩ := isLatticeWord_append_singleton.mp hr
    -- Row `k` of `P` ends in a corner, so reverse insertion from it undoes a row insertion.
    have hcorner : (P.getD (k + 1) []).length < (P.getD k []).length := by
      have := hr'.count_succ_le k
      simp only [hshape, count_append, count_singleton, beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨x, -, hins, hidx⟩ := rowInsert_reverseRowInsert hP hcorner
    have hshape' (i : ℕ) : ((reverseRowInsert k P).1.getD i []).length = r.count i := by
      rw [length_getD_reverseRowInsert hP hcorner, hshape, count_append, count_singleton]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨w, hw⟩ := ih _ (hP.reverseRowInsert hcorner) hr' hshape'
    exact ⟨w ++ [x], by simp [hw, hins, hidx]⟩

/-- **The Robinson--Schensted correspondence**: inserting the letters of a word into the empty
tableau and recording the rows of the new cells is a bijection from words onto the pairs of a
tableau and a lattice word such that row `i` of the tableau has as many cells as the lattice word
has letters `i`. -/
noncomputable def robinsonSchenstedEquiv :
    List α ≃ {p : List (List α) × List ℕ //
      p.1.IsTableauRows ∧ p.2.IsLatticeWord ∧ ∀ i, (p.1.getD i []).length = p.2.count i} :=
  Equiv.ofBijective (fun w => ⟨robinsonSchensted w, exists_robinsonSchensted_eq_iff.mp ⟨w, rfl⟩⟩)
    ⟨fun _ _ h => robinsonSchensted_injective (congrArg Subtype.val h),
      fun p => (exists_robinsonSchensted_eq_iff.mpr p.property).imp fun _ hw => Subtype.ext hw⟩

/-- `robinsonSchenstedEquiv` sends a word to its insertion tableau and recording word. -/
@[simp]
theorem robinsonSchenstedEquiv_apply_coe (w : List α) :
    (robinsonSchenstedEquiv w : List (List α) × List ℕ) = robinsonSchensted w := (rfl)

end TauCeti
