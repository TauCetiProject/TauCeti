/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex
public import Mathlib.Order.WellFoundedSet
import TauCeti.Data.NNRat.BoundedDen
import TauCeti.Data.List.Lex
import TauCeti.Order.WellFounded.ListLex
import TauCeti.Order.WellFounded.Set

/-!
# Invariant words of Bierstone and Milman

The desingularization algorithm of Bierstone and Milman blows up, step by step, the locus where a
local invariant is largest. At a point of a blowup tower, this invariant is a finite word
`inv = (H, s₁; ν₂, s₂; …; ν_t, s_t; ν_{t+1})`:

* the first entry `H : ℕ → ℕ∞` is a Hilbert–Samuel function;
* each `s_r` is a counter, the number of old exceptional divisors in the `r`-th block of the
  exceptional history;
* each `ν_r` with `2 ≤ r ≤ t` is a positive rational number, a residual order;
* the terminal entry `ν_{t+1}` is either `0`, when the residual presentation is monomial, or `∞`,
  when the coefficient presentation is zero.

This file defines these words (`TauCeti.InvariantWord`) and the *scheduling order* on them, the
linear order in which the algorithm compares the values of the invariant. Words are compared
lexicographically, entry by entry: the first entries by the lexicographic order of `Lex (ℕ → ℕ∞)`,
which compares two Hilbert–Samuel functions at the least argument where they differ, the counters
as natural numbers and the residual orders as elements of `WithTop ℚ≥0`. The terminal values `0`
and `∞` are distinct, with `0 < ν < ∞` for every positive rational `ν`; hence a word ending in `0`
lies below every word continuing its residual entries, and a word ending in `∞` lies above them
(`TauCeti.InvariantWord.lt_iff_terminal_eq_zero_of_prefix`).
The pointwise comparison of Hilbert–Samuel functions used in geometric estimates is a partial
order; the scheduling order extends it (`TauCeti.InvariantWord.lt_of_hilbertSamuel_lt`).

Truncating a word after the first `k` entries of its tail (`TauCeti.InvariantWord.truncate`) is
monotone, so a decrease of a truncation forces a decrease of the word.

The algorithm terminates because the invariant cannot decrease forever. In bounded ambient
dimension the realized words have boundedly many entries, their first entries are Hilbert–Samuel
functions of ideals of a fixed power series ring, which form a well-founded set in the
lexicographic order (`MvPowerSeries.isWF_range_toLex_localQuotientHilbertSamuel`), and their
residual orders have denominators bounded on each stratum where the preceding entries are fixed.
Any set of words with these three properties is well-founded
(`TauCeti.InvariantWord.isWF_of_length_residuals_le`), so every nonincreasing sequence of its
words is eventually constant
(`TauCeti.InvariantWord.exists_forall_ge_eq_of_antitone_of_length_residuals_le`).

## Main definitions

* `TauCeti.InvariantWord`: an invariant word `(H, s₁; ν₂, s₂; …; ν_t, s_t; ν_{t+1})`.
* `TauCeti.InvariantWord.tail`: its entries after `(H, s₁)`, as a list of pairs `(ν_r, s_r)`
  closed by the terminal pair `(ν_{t+1}, 0)`.
* `TauCeti.InvariantWord.instLinearOrder`: the scheduling order.
* `TauCeti.InvariantWord.truncate`: the truncation after the first `k` entries of the tail.

## Main results

* `TauCeti.InvariantWord.lt_iff`: words are compared by their first entries, then by their first
  counters, then by their tails.
* `TauCeti.InvariantWord.tail_lt_tail_iff`: the tails are compared at the first entry where they
  differ; no tail is a proper prefix of another (`TauCeti.InvariantWord.tail_eq_of_prefix`).
* `TauCeti.InvariantWord.truncate_monotone`: truncation is monotone.
* `TauCeti.InvariantWord.isWF_of_length_residuals_le`: well-foundedness of sets of words of bounded
  depth with well-founded first entries and bounded denominators.

## References

* Edward Bierstone and Pierre D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997), 207–302,
  Remarks 1.3, Theorem 1.14, 6.15–6.16 and Remarks 9.15.
* Edward Bierstone, Pierre D. Milman and Michael Temkin, *𝒬-universal desingularization*, Asian
  J. Math. 15 (2011), 229–249, §6.1.
-/

public section

namespace TauCeti

/-- An *invariant word* `(H, s₁; ν₂, s₂; …; ν_t, s_t; ν_{t+1})` of Bierstone and Milman: a
Hilbert–Samuel function `H`, a counter `s₁`, finitely many pairs `(ν_r, s_r)` of a positive rational
residual order and a counter, and a terminal residual order `ν_{t+1}`, which is `0` or `∞`. -/
@[ext]
structure InvariantWord where
  /-- The first entry `H`, a Hilbert–Samuel function. -/
  hilbertSamuel : ℕ → ℕ∞
  /-- The first counter `s₁`. -/
  firstCounter : ℕ
  /-- The pairs `(ν_r, s_r)` for `2 ≤ r ≤ t`, of a residual order and a counter. -/
  residuals : List (ℚ≥0 × ℕ)
  /-- The residual orders `ν_r` before the terminal one are positive. -/
  residual_pos : ∀ e ∈ residuals, 0 < e.1
  /-- The terminal residual order `ν_{t+1}`. -/
  terminal : WithTop ℚ≥0
  /-- The terminal residual order is `0` or `∞`. -/
  terminal_eq : terminal = 0 ∨ terminal = ⊤

namespace InvariantWord

variable {w w' : InvariantWord}

/-- The entries of an invariant word after `(H, s₁)`: the pairs `(ν_r, s_r)`, ordered
lexicographically, followed by the terminal pair `(ν_{t+1}, 0)`. -/
def tail (w : InvariantWord) : List (WithTop ℚ≥0 ×ₗ ℕ) :=
  w.residuals.map (fun e ↦ toLex ((e.1 : WithTop ℚ≥0), e.2)) ++ [toLex (w.terminal, 0)]

theorem tail_def (w : InvariantWord) :
    w.tail =
      w.residuals.map (fun e ↦ toLex ((e.1 : WithTop ℚ≥0), e.2)) ++ [toLex (w.terminal, 0)] :=
  (rfl)

@[simp]
theorem length_tail (w : InvariantWord) : w.tail.length = w.residuals.length + 1 := by
  simp [tail_def]

@[simp]
theorem getElem_tail_of_lt {k : ℕ} (hk : k < w.residuals.length) :
    w.tail[k]'(by simp; omega) = toLex ((w.residuals[k].1 : WithTop ℚ≥0), w.residuals[k].2) := by
  simp only [tail_def]
  rw [List.getElem_append_left (by simpa using hk), List.getElem_map]

@[simp]
theorem getElem_tail_length :
    w.tail[w.residuals.length]'(by simp) = toLex (w.terminal, 0) := by
  simp [tail_def, List.getElem_append_right]

/-- The first `k` entries of the tail of a word of depth at least `k` record exactly its first `k`
residual entries. -/
theorem take_tail_of_le {k : ℕ} (hk : k ≤ w.residuals.length) :
    w.tail.take k = (w.residuals.take k).map (fun e ↦ toLex ((e.1 : WithTop ℚ≥0), e.2)) := by
  rw [tail_def, List.take_append_of_le_length (by simpa using hk), List.map_take]

/-- No tail of an invariant word is a proper prefix of another: at the index of the terminal pair
of the shorter tail, the longer one has a pair with a positive rational residual order. -/
theorem tail_eq_of_prefix (h : w.tail <+: w'.tail) : w.tail = w'.tail := by
  refine h.eq_of_length (le_antisymm h.length_le (not_lt.mp fun hlt ↦ ?_))
  simp only [length_tail, add_lt_add_iff_right] at hlt
  have he := h.getElem (i := w.residuals.length) (by simp)
  rw [getElem_tail_length, getElem_tail_of_lt hlt, toLex_inj, Prod.mk.injEq] at he
  have hpos := w'.residual_pos _ (List.getElem_mem hlt)
  rcases w.terminal_eq with h0 | h0 <;> rw [h0] at he
  · exact hpos.ne' (WithTop.coe_eq_zero.mp he.1.symm)
  · exact WithTop.coe_ne_top he.1.symm

/-- **First differing entry.** The tails of two invariant words are compared at the first entry
where they differ. -/
theorem tail_lt_tail_iff :
    w.tail < w'.tail ↔ ∃ (i : ℕ) (h : i < w.tail.length) (h' : i < w'.tail.length),
      (∀ j (hj : j < i), w.tail[j] = w'.tail[j]) ∧ w.tail[i] < w'.tail[i] := by
  refine List.lt_iff_exists.trans (or_iff_right fun ⟨htake, hlt⟩ ↦ hlt.ne ?_)
  exact congrArg List.length (tail_eq_of_prefix (List.prefix_iff_eq_take.mpr htake))

/-- The key of an invariant word: its first entry, first counter and tail, ordered
lexicographically. The scheduling order is the order of keys. -/
def key (w : InvariantWord) : Lex (ℕ → ℕ∞) ×ₗ ℕ ×ₗ List (WithTop ℚ≥0 ×ₗ ℕ) :=
  toLex (toLex w.hilbertSamuel, toLex (w.firstCounter, w.tail))

theorem key_def (w : InvariantWord) :
    w.key = toLex (toLex w.hilbertSamuel, toLex (w.firstCounter, w.tail)) :=
  (rfl)

theorem key_injective : Function.Injective key := by
  rintro ⟨H, s, r, hr, t, ht⟩ ⟨H', s', r', hr', t', ht'⟩ h
  simp only [key_def, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨hmap, hlast⟩ := List.append_inj' h rfl
  have hinj : Function.Injective fun e : ℚ≥0 × ℕ ↦ toLex ((e.1 : WithTop ℚ≥0), e.2) :=
    fun e e' he ↦ by
      simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at he
      exact Prod.ext he.1 he.2
  obtain rfl := List.map_injective_iff.mpr hinj hmap
  simp only [List.cons.injEq, toLex_inj, Prod.mk.injEq, and_true] at hlast
  subst hlast
  rfl

/-- The *scheduling order* on invariant words: the lexicographic order of their first entries in
`Lex (ℕ → ℕ∞)`, their first counters and their tails. -/
noncomputable instance instLinearOrder : LinearOrder InvariantWord :=
  LinearOrder.lift' key key_injective

theorem lt_iff_key_lt : w < w' ↔ w.key < w'.key := (Iff.rfl)

theorem le_iff_key_le : w ≤ w' ↔ w.key ≤ w'.key := (Iff.rfl)

/-- Invariant words are compared by their first entries, then by their first counters, then by
their tails. -/
theorem lt_iff : w < w' ↔ toLex w.hilbertSamuel < toLex w'.hilbertSamuel ∨
    w.hilbertSamuel = w'.hilbertSamuel ∧ (w.firstCounter < w'.firstCounter ∨
      w.firstCounter = w'.firstCounter ∧ w.tail < w'.tail) := by
  simp only [lt_iff_key_lt, key_def, Prod.Lex.toLex_lt_toLex, toLex_inj]

/-- Two invariant words with the same first entry and first counter are compared by their
tails. -/
theorem lt_iff_tail_lt (hH : w.hilbertSamuel = w'.hilbertSamuel)
    (hs : w.firstCounter = w'.firstCounter) : w < w' ↔ w.tail < w'.tail := by
  simp [lt_iff, hH, hs]

/-- A first entry that is smaller in the lexicographic order makes the word smaller, even when
the two Hilbert–Samuel functions are incomparable pointwise. -/
theorem lt_of_toLex_hilbertSamuel_lt (h : toLex w.hilbertSamuel < toLex w'.hilbertSamuel) :
    w < w' :=
  lt_iff.mpr (Or.inl h)

/-- **The scheduling order extends the geometric order.** A first entry that is pointwise smaller
makes the word smaller. -/
theorem lt_of_hilbertSamuel_lt (h : w.hilbertSamuel < w'.hilbertSamuel) : w < w' :=
  lt_of_toLex_hilbertSamuel_lt (Pi.toLex_strictMono h)

/-- The first entry of an invariant word is monotone for the scheduling order. -/
theorem toLex_hilbertSamuel_le_toLex_hilbertSamuel (h : w ≤ w') :
    toLex w.hilbertSamuel ≤ toLex w'.hilbertSamuel :=
  Prod.Lex.monotone_fst _ _ (le_iff_key_le.mp h)

/-- Two invariant words with the same first entry, first counter and residual entries are
compared by their terminal residual orders. -/
theorem lt_iff_terminal_lt (hH : w.hilbertSamuel = w'.hilbertSamuel)
    (hs : w.firstCounter = w'.firstCounter) (hr : w.residuals = w'.residuals) :
    w < w' ↔ w.terminal < w'.terminal := by
  rw [lt_iff_tail_lt hH hs, tail_def, tail_def, hr, List.append_left_lt_iff, List.cons_lt_cons_iff,
    Prod.Lex.toLex_lt_toLex]
  simp

/-- **Terminal `0` comes first, terminal `∞` last.** Let `w` and `w'` have the same first entry
and first counter, and let the residual entries of `w'` strictly extend those of `w`. Then `w` lies
below `w'` exactly when `w` ends in `0`: the terminal pair of `w` is compared with a positive
rational residual order of `w'`. -/
theorem lt_iff_terminal_eq_zero_of_prefix (hH : w.hilbertSamuel = w'.hilbertSamuel)
    (hs : w.firstCounter = w'.firstCounter) (hr : w.residuals <+: w'.residuals)
    (hne : w.residuals ≠ w'.residuals) : w < w' ↔ w.terminal = 0 := by
  obtain ⟨_ | ⟨e, u⟩, hu⟩ := hr
  · exact absurd (by simpa using hu) hne
  have he : 0 < e.1 := w'.residual_pos e (by simp [← hu])
  rw [lt_iff_tail_lt hH hs, tail_def, tail_def, ← hu]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    List.append_left_lt_iff, List.cons_lt_cons_iff, Prod.Lex.toLex_lt_toLex, toLex_inj,
    Prod.mk.injEq]
  rcases w.terminal_eq with h0 | h0 <;> simp [h0, he, he.ne']

/-- A word ending in `0` lies below every word with the same first entry and first counter whose
residual entries strictly extend its own. -/
theorem lt_of_terminal_eq_zero (hH : w.hilbertSamuel = w'.hilbertSamuel)
    (hs : w.firstCounter = w'.firstCounter) (hr : w.residuals <+: w'.residuals)
    (hne : w.residuals ≠ w'.residuals) (h0 : w.terminal = 0) : w < w' :=
  (lt_iff_terminal_eq_zero_of_prefix hH hs hr hne).mpr h0

/-- A word ending in `∞` lies above every word with the same first entry and first counter whose
residual entries strictly extend its own. -/
theorem gt_of_terminal_eq_top (hH : w.hilbertSamuel = w'.hilbertSamuel)
    (hs : w.firstCounter = w'.firstCounter) (hr : w.residuals <+: w'.residuals)
    (hne : w.residuals ≠ w'.residuals) (htop : w.terminal = ⊤) : w' < w := by
  refine lt_of_le_of_ne (not_lt.mp fun h ↦ ?_) fun h ↦ hne (congrArg residuals h).symm
  exact WithTop.top_ne_zero (htop ▸ (lt_iff_terminal_eq_zero_of_prefix hH hs hr hne).mp h)

/-- The truncation `(H, s₁; ν₂, s₂; …)` of an invariant word after the first `k` entries of its
tail, ordered lexicographically. For `k` at most the number of residual pairs it records exactly
the first `k` of them (`TauCeti.InvariantWord.take_tail_of_le`); beyond, it is the whole word. -/
def truncate (w : InvariantWord) (k : ℕ) : Lex (ℕ → ℕ∞) ×ₗ ℕ ×ₗ List (WithTop ℚ≥0 ×ₗ ℕ) :=
  toLex (toLex w.hilbertSamuel, toLex (w.firstCounter, w.tail.take k))

theorem truncate_def (w : InvariantWord) (k : ℕ) :
    w.truncate k = toLex (toLex w.hilbertSamuel, toLex (w.firstCounter, w.tail.take k)) :=
  (rfl)

@[simp]
theorem truncate_eq_key {k : ℕ} (hk : w.residuals.length < k) : w.truncate k = w.key := by
  rw [truncate_def, key_def, List.take_of_length_le (by simp; omega)]

theorem truncate_eq_truncate_iff {k : ℕ} :
    w.truncate k = w'.truncate k ↔ w.hilbertSamuel = w'.hilbertSamuel ∧
      w.firstCounter = w'.firstCounter ∧ w.tail.take k = w'.tail.take k := by
  simp only [truncate_def, toLex_inj, Prod.mk.injEq]

/-- **Truncation is monotone.** -/
theorem truncate_monotone (k : ℕ) : Monotone fun w : InvariantWord ↦ w.truncate k := by
  intro w w' h
  rw [le_iff_key_le] at h
  simp only [key_def, Prod.Lex.toLex_le_toLex] at h
  simp only [truncate_def, Prod.Lex.toLex_le_toLex]
  rcases h with h | ⟨h₁, h | ⟨h₂, h⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁, Or.inl h⟩
  · exact Or.inr ⟨h₁, Or.inr ⟨h₂, List.take_le_take_of_le h k⟩⟩

/-- A decrease of a truncation forces a decrease of the word. -/
theorem lt_of_truncate_lt {k : ℕ} (h : w.truncate k < w'.truncate k) : w < w' :=
  (truncate_monotone k).reflect_lt h

/-! ### Well-foundedness -/

/-- The pairs that can occur in the tail of a word whose residual orders have denominators at most
`D`. -/
private def boundedTailEntries (D : ℕ) : Set (WithTop ℚ≥0 ×ₗ ℕ) :=
  {b | b = toLex (0, 0) ∨ b = toLex (⊤, 0) ∨
    ∃ q : ℚ≥0, ∃ s : ℕ, q.den ≤ D ∧ b = toLex ((q : WithTop ℚ≥0), s)}

private theorem isWF_boundedTailEntries (D : ℕ) : (boundedTailEntries D).IsWF := by
  refine (Set.PartiallyWellOrderedOn.subsetProdLex ?_ fun _ ↦ Set.IsPWO.of_linearOrder _).isWF
  refine (((Set.toFinite {0, ⊤}).isPWO).union
    ((NNRat.isWF_setOf_den_le D).isPWO.image_of_monotone WithTop.coe_mono)).mono ?_
  rintro _ ⟨b, hb, rfl⟩
  rcases hb with rfl | rfl | ⟨q, s, hq, rfl⟩
  · simp
  · simp
  · exact Or.inr ⟨q, hq, rfl⟩

private theorem getElem_tail_mem_boundedTailEntries {k D : ℕ} (hk : k < w.tail.length)
    (hD : ∀ e ∈ w.residuals[k]?, e.1.den ≤ D) : w.tail[k] ∈ boundedTailEntries D := by
  rcases (Nat.lt_succ_iff.mp (by simpa using hk)).lt_or_eq with hk' | hk'
  · exact Or.inr (Or.inr ⟨_, _, hD _ (List.getElem?_eq_getElem hk'), getElem_tail_of_lt hk'⟩)
  · simp only [hk', getElem_tail_length]
    rcases w.terminal_eq with h0 | h0 <;> simp [boundedTailEntries, h0]

/-- **Well-foundedness of invariant words.** A set `S` of invariant words is well-founded for the
scheduling order if its first entries form a well-founded set in `Lex (ℕ → ℕ∞)`, its words have
at most `n` residual pairs, and on each stratum of words with a fixed truncation after `k` entries
the next residual orders have bounded denominators. -/
theorem isWF_of_length_residuals_le {S : Set InvariantWord} (n : ℕ)
    (hH : ((fun w : InvariantWord ↦ toLex w.hilbertSamuel) '' S).IsWF)
    (hlen : ∀ w ∈ S, w.residuals.length ≤ n)
    (hden : ∀ k, ∀ w ∈ S, ∃ D : ℕ, ∀ w' ∈ S, w'.truncate k = w.truncate k →
      ∀ e ∈ w'.residuals[k]?, e.1.den ≤ D) :
    S.IsWF := by
  -- The scheduling order is the order of keys, which is lexicographic in the first entry, the
  -- first counter and the tail. The first entries and first counters are well-founded; on each
  -- fibre, the tails are lists of bounded length whose next entries have bounded denominators.
  suffices h : (key '' S).IsWF from
    (Set.wellFoundedOn_image.mp h).mono' fun _ _ _ _ h ↦ lt_iff_key_lt.mp h
  have hmem {a : Lex (ℕ → ℕ∞)} {s : ℕ} {l : List (WithTop ℚ≥0 ×ₗ ℕ)}
      (h : toLex (a, toLex (s, l)) ∈ key '' S) :
      ∃ w ∈ S, toLex w.hilbertSamuel = a ∧ w.firstCounter = s ∧ w.tail = l := by
    obtain ⟨w, hw, hkey⟩ := h
    simp only [key_def, toLex_inj, Prod.mk.injEq] at hkey
    exact ⟨w, hw, hkey.1, hkey.2.1, hkey.2.2⟩
  rw [← Set.isPWO_iff_isWF]
  refine Set.PartiallyWellOrderedOn.subsetProdLex (hH.isPWO.mono ?_) fun a ↦ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  refine Set.PartiallyWellOrderedOn.subsetProdLex (Set.IsPWO.of_linearOrder _) fun s ↦ ?_
  rw [Set.isPWO_iff_isWF]
  refine List.isWF_of_length_le (n + 1) (fun l hl ↦ ?_) fun p ↦ ?_
  · obtain ⟨w, hw, -, -, rfl⟩ := hmem hl
    simpa using hlen w hw
  by_cases hne : ∃ b l, toLex (a, toLex (s, l)) ∈ key '' S ∧ p ++ [b] <+: l
  swap
  · exact Set.subsingleton_empty.isWF.mono fun b ⟨l, hl, hp⟩ ↦ (hne ⟨b, l, hl, hp⟩).elim
  obtain ⟨b₀, l₀, hl₀, hp₀⟩ := hne
  obtain ⟨w₀, hw₀, rfl, rfl, rfl⟩ := hmem hl₀
  obtain ⟨D, hD⟩ := hden p.length w₀ hw₀
  refine (isWF_boundedTailEntries D).mono ?_
  rintro b ⟨l, hl, hp⟩
  obtain ⟨w, hw, hwH, hws, rfl⟩ := hmem hl
  -- The tail of `w` starts with `p`, as does the tail of `w₀`, and continues with `b`.
  have htake (v : InvariantWord) (c) (hv : p ++ [c] <+: v.tail) : v.tail.take p.length = p :=
    (List.prefix_iff_eq_take.mp ((List.prefix_append p [c]).trans hv)).symm
  have hk : p.length < w.tail.length := by
    have := hp.length_le
    simp only [List.length_append, List.length_singleton] at this
    omega
  rw [show b = w.tail[p.length] by simpa using hp.getElem (i := p.length) (by simp)]
  exact getElem_tail_mem_boundedTailEntries hk <| hD w hw <| truncate_eq_truncate_iff.mpr
    ⟨toLex_inj.mp hwH, hws, (htake w _ hp).trans (htake w₀ _ hp₀).symm⟩

/-- **Stabilization of invariant words.** Under the hypotheses of
`TauCeti.InvariantWord.isWF_of_length_residuals_le`, every nonincreasing sequence of words of `S`
is eventually constant. -/
theorem exists_forall_ge_eq_of_antitone_of_length_residuals_le {S : Set InvariantWord} (n : ℕ)
    (hH : ((fun w : InvariantWord ↦ toLex w.hilbertSamuel) '' S).IsWF)
    (hlen : ∀ w ∈ S, w.residuals.length ≤ n)
    (hden : ∀ k, ∀ w ∈ S, ∃ D : ℕ, ∀ w' ∈ S, w'.truncate k = w.truncate k →
      ∀ e ∈ w'.residuals[k]?, e.1.den ≤ D)
    {w : ℕ → InvariantWord} (hw : ∀ j, w j ∈ S) (h : Antitone w) :
    ∃ j₀, ∀ j, j₀ ≤ j → w j = w j₀ :=
  (isWF_of_length_residuals_le n hH hlen hden).exists_forall_ge_eq_of_antitone hw h

/-! ### Examples -/

/-- With the same first entry, the word `(H, 0; 5/2, 0; 1, 0; ∞)` of `x₃² − x₁²x₂³` at the origin
exceeds `(H, 0; 3/2, 1; 1, 0; ∞)`: residual orders are compared before the counters that follow
them. -/
example (H : ℕ → ℕ∞) :
    (⟨H, 0, [(3 / 2, 1), (1, 0)], by norm_num, ⊤, Or.inr rfl⟩ : InvariantWord) <
      ⟨H, 0, [(5 / 2, 0), (1, 0)], by norm_num, ⊤, Or.inr rfl⟩ := by
  rw [lt_iff_tail_lt (by rfl) (by rfl)]
  simp only [tail_def, List.map_cons, List.map_nil, List.cons_append, List.cons_lt_cons_iff,
    Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_coe]
  norm_num

/-- With the same first and residual entries, the first differing counter decides. -/
example (H : ℕ → ℕ∞) :
    (⟨H, 0, [(3 / 2, 0)], by norm_num, ⊤, Or.inr rfl⟩ : InvariantWord) <
      ⟨H, 0, [(3 / 2, 1)], by norm_num, ⊤, Or.inr rfl⟩ := by
  rw [lt_iff_tail_lt (by rfl) (by rfl)]
  simp [tail_def, List.cons_lt_cons_iff, Prod.Lex.toLex_lt_toLex]

/-- A word ending in `0` lies below the word with the same entries ending in `∞`. -/
example (H : ℕ → ℕ∞) :
    (⟨H, 0, [(3 / 2, 0)], by norm_num, 0, Or.inl rfl⟩ : InvariantWord) <
      ⟨H, 0, [(3 / 2, 0)], by norm_num, ⊤, Or.inr rfl⟩ :=
  (lt_iff_terminal_lt (by rfl) (by rfl) (by rfl)).mpr (WithTop.coe_lt_top _)

end InvariantWord

end TauCeti
