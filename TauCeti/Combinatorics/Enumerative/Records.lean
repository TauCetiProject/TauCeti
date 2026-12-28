/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.PartialSups

/-!
# Records of words

A *left-to-right maximum*, or *record*, of a word `w : Fin n → α` is a position whose letter is
larger than every earlier letter; a *left-to-right minimum* is a position whose letter is smaller
than every earlier letter. The first position of a nonempty word is both.

For an injective word, for instance a permutation of `Fin n` in one-line notation, the records are
the positions at which the running maximum `partialSups w` is attained
(`Function.Injective.mem_ltrMaxima_iff_partialSups_eq`). For every word, the running maximum is
attained at a record (`TauCeti.exists_mem_ltrMaxima_eq_partialSups`).

## Main definitions

* `TauCeti.ltrMaxima w`: the positions `i` of a word with `w j < w i` for every `j < i`.
* `TauCeti.ltrMinima w`: the positions `i` of a word with `w i < w j` for every `j < i`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §§1.3 and 1.5.
* The definitions of `TauCeti.ltrMaxima` and `TauCeti.ltrMinima` follow
  `EnumerativeCombinatorics.ltrMaxima` in `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics.ltrMinima` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant, Apache-2.0.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

section LT

variable {α : Type*} [LT α] [DecidableLT α]

/-- The **left-to-right maxima**, or records, of a word `w : Fin n → α`: the positions whose letter
is larger than every earlier letter. -/
def ltrMaxima (w : Fin n → α) : Finset (Fin n) :=
  {i | ∀ j < i, w j < w i}

/-- The **left-to-right minima** of a word `w : Fin n → α`: the positions whose letter is smaller
than every earlier letter. -/
def ltrMinima (w : Fin n → α) : Finset (Fin n) :=
  {i | ∀ j < i, w i < w j}

/-- A position is a left-to-right maximum exactly when its letter is larger than every earlier
letter. -/
@[simp]
theorem mem_ltrMaxima {w : Fin n → α} {i : Fin n} : i ∈ ltrMaxima w ↔ ∀ j < i, w j < w i := by
  simp [ltrMaxima]

/-- A position is a left-to-right minimum exactly when its letter is smaller than every earlier
letter. -/
@[simp]
theorem mem_ltrMinima {w : Fin n → α} {i : Fin n} : i ∈ ltrMinima w ↔ ∀ j < i, w i < w j := by
  simp [ltrMinima]

/-- The first position of a word is a left-to-right maximum. -/
theorem zero_mem_ltrMaxima [NeZero n] (w : Fin n → α) : 0 ∈ ltrMaxima w := by
  simp

/-- The first position of a word is a left-to-right minimum. -/
theorem zero_mem_ltrMinima [NeZero n] (w : Fin n → α) : 0 ∈ ltrMinima w := by
  simp

/-- Reversing the order of the letters turns left-to-right minima into left-to-right maxima. -/
@[simp]
theorem ltrMaxima_toDual_comp (w : Fin n → α) :
    ltrMaxima (OrderDual.toDual ∘ w) = ltrMinima w := by
  ext i
  simp

/-- Reversing the order of the letters turns left-to-right maxima into left-to-right minima. -/
@[simp]
theorem ltrMinima_toDual_comp (w : Fin n → α) :
    ltrMinima (OrderDual.toDual ∘ w) = ltrMaxima w := by
  ext i
  simp

end LT

section LinearOrder

variable {α β : Type*} [LinearOrder α]

/-- Relabelling the letters along a strictly monotone map preserves the left-to-right maxima of a
word. -/
theorem _root_.StrictMono.ltrMaxima_comp [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictMono f) (w : Fin n → α) : ltrMaxima (f ∘ w) = ltrMaxima w := by
  ext i
  simp [hf.lt_iff_lt]

/-- Relabelling the letters along a strictly monotone map preserves the left-to-right minima of a
word. -/
theorem _root_.StrictMono.ltrMinima_comp [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictMono f) (w : Fin n → α) : ltrMinima (f ∘ w) = ltrMinima w := by
  ext i
  simp [hf.lt_iff_lt]

/-- Relabelling the letters along a strictly antitone map turns left-to-right minima into
left-to-right maxima. -/
theorem _root_.StrictAnti.ltrMaxima_comp [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictAnti f) (w : Fin n → α) : ltrMaxima (f ∘ w) = ltrMinima w := by
  ext i
  simp [hf.lt_iff_gt]

/-- Relabelling the letters along a strictly antitone map turns left-to-right maxima into
left-to-right minima. -/
theorem _root_.StrictAnti.ltrMinima_comp [Preorder β] [DecidableLT β] {f : α → β}
    (hf : StrictAnti f) (w : Fin n → α) : ltrMinima (f ∘ w) = ltrMaxima w := by
  ext i
  simp [hf.lt_iff_gt]

end LinearOrder

/-- In an injective word, a position is a left-to-right maximum exactly when its letter is the
running maximum of the word there. -/
theorem _root_.Function.Injective.mem_ltrMaxima_iff_partialSups_eq {α : Type*} [SemilatticeSup α]
    [DecidableLT α] {w : Fin n → α} (hw : Function.Injective w) {i : Fin n} :
    i ∈ ltrMaxima w ↔ partialSups w i = w i := by
  rw [mem_ltrMaxima, ← (le_partialSups w i).ge_iff_eq', partialSups_le_iff]
  exact ⟨fun h j hj => hj.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hj => (h j hj).le,
    fun h j hj => (h j hj.le).lt_of_ne (hw.ne hj.ne)⟩

/-- The running maximum of a word is attained at a left-to-right maximum. -/
theorem exists_mem_ltrMaxima_eq_partialSups {α : Type*} [LinearOrder α] (w : Fin n → α)
    (j : Fin n) : ∃ i ∈ ltrMaxima w, i ≤ j ∧ w i = partialSups w j := by
  -- Take the first position at which the running maximum is attained.
  obtain ⟨i₀, hi₀, h₀⟩ := exists_partialSups_eq w j
  obtain ⟨i, hi, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun i => w i = partialSups w j) i₀ h₀.symm
  refine ⟨i, mem_ltrMaxima.2 fun k hk => ?_, hi.trans hi₀, hmin.prop⟩
  exact (hmin.prop ▸ le_partialSups_of_le w (hk.le.trans (hi.trans hi₀))).lt_of_ne
    fun h => hmin.not_prop_of_lt hk (h.trans hmin.prop)

end TauCeti
