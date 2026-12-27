/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import TauCeti.Combinatorics.Enumerative.Descent

/-!
# Alternating words

A word `u : Fin n → L` is *alternating* when its descents are exactly the even positions
`0, 2, 4, …` below `n - 1`, and *reverse alternating* when they are exactly the odd positions
`1, 3, 5, …` below `n - 1`. For a word with distinct letters this means `u 0 > u 1 < u 2 > u 3 < ⋯`
and `u 0 < u 1 > u 2 < u 3 > ⋯`. For such words, reversing the order of the alphabet exchanges the
two conditions.

## Main definitions

* `TauCeti.IsAlternating u`: the descents of `u` are exactly the even positions below `n - 1`.
* `TauCeti.IsReverseAlternating u`: the descents of `u` are exactly the odd positions below `n - 1`.

## Main results

* `TauCeti.isAlternating_iff`, `TauCeti.isReverseAlternating_iff`: the letters at the positions `i`
  and `i + 1` decrease exactly when `i` is even, respectively odd.
* `TauCeti.isAlternating_iff_descentSubset_eq`, `TauCeti.isReverseAlternating_iff_descentSubset_eq`:
  the same conditions with the descent positions counted from `1`, where the parities are exchanged.
* `StrictMono.isAlternating_comp_iff`, `TauCeti.isAlternating_standardize`,
  `StrictMono.isReverseAlternating_comp_iff`, `TauCeti.isReverseAlternating_standardize`: relabeling
  the letters along a strictly monotone map and standardizing do not change whether a word is
  alternating or reverse alternating.
* `TauCeti.isReverseAlternating_toDual_comp`, `TauCeti.isAlternating_toDual_comp`: a word with
  distinct letters is alternating exactly when it is reverse alternating for the reversed order of
  the letters, and conversely.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, p. 39, and §1.6.1,
  p. 54.
* `TauCeti.isAlternating_iff` is the definition `IsAlternating` in
  `EnumerativeCombinatorics/Definitions.lean` of AxiomMath/EnumerativeCombinatorics by Colin Defant
  (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. The reverse alternating words and
  the descent positions counted from `1` follow `IsReverseAlternating` in
  `EnumerativeCombinatorics/Permutation/DescentSet.lean` and `isReverseAlternating_iff_descentSet`
  in `EnumerativeCombinatorics/Permutation/CDIndex/MEquivalence.lean` there.
-/

public section

namespace TauCeti

variable {L : Type*} [LT L] [DecidableLT L] {n : ℕ}

/-- A word `u : Fin n → L` is **alternating** when its descents are exactly the even positions
`0, 2, 4, …` below `n - 1`. For distinct letters this means `u 0 > u 1 < u 2 > ⋯`. -/
def IsAlternating (u : Fin n → L) : Prop :=
  descentSet u = {i ∈ Finset.range (n - 1) | Even i}

theorem isAlternating_def {u : Fin n → L} :
    IsAlternating u ↔ descentSet u = {i ∈ Finset.range (n - 1) | Even i} := Iff.rfl

instance (u : Fin n → L) : Decidable (IsAlternating u) :=
  decidable_of_iff _ isAlternating_def.symm

/-- A word is alternating exactly when, for every two consecutive positions `i` and `i + 1`, its
letters decrease from `i` to `i + 1` if and only if `i` is even. -/
theorem isAlternating_iff {u : Fin n → L} :
    IsAlternating u ↔ ∀ i (h : i + 1 < n), u ⟨i + 1, h⟩ < u ⟨i, by omega⟩ ↔ Even i := by
  simp only [isAlternating_def, Finset.ext_iff, mem_descentSet, Finset.mem_filter,
    Finset.mem_range]
  exact forall_congr' fun i ↦ by grind

/-- A word with at most one letter is alternating. -/
theorem isAlternating_of_le_one (hn : n ≤ 1) (u : Fin n → L) : IsAlternating u :=
  isAlternating_iff.2 fun i h ↦ by omega

/-- Relabeling the letters along a strictly monotone map does not change whether a word is
alternating. -/
theorem _root_.StrictMono.isAlternating_comp_iff {L L' : Type*} [LinearOrder L] [Preorder L']
    [DecidableLT L'] {f : L → L'} (hf : StrictMono f) {u : Fin n → L} :
    IsAlternating (f ∘ u) ↔ IsAlternating u := by
  rw [isAlternating_def, isAlternating_def, hf.descentSet_comp]

/-- A word is alternating exactly when its standardization is. -/
@[simp]
theorem isAlternating_standardize {L : Type*} [LinearOrder L] {u : Fin n → L} :
    IsAlternating (Tuple.standardize u) ↔ IsAlternating u := by
  rw [isAlternating_def, isAlternating_def, descentSet_standardize]

/-- A condition on the descents counted from `0`, restated for the descents counted from `1`. -/
private theorem descentSet_eq_filter_iff {u : Fin n → L} {p q : ℕ → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ i, q (i + 1) ↔ p i) :
    descentSet u = {i ∈ Finset.range (n - 1) | p i} ↔
      descentSubset u = {s ∈ Finset.Icc 1 (n - 1) | q s} := by
  rw [descentSubset_def, ← (Finset.image_injective (add_left_injective 1)).eq_iff]
  congr! 1
  ext s
  cases s <;> simp [h, Nat.lt_iff_add_one_le]

/-- A word of length `n` is alternating exactly when its descent positions, counted from `1`, are
the odd numbers in `{1, …, n - 1}`. -/
theorem isAlternating_iff_descentSubset_eq {u : Fin n → L} :
    IsAlternating u ↔ descentSubset u = {s ∈ Finset.Icc 1 (n - 1) | Odd s} :=
  isAlternating_def.trans <| descentSet_eq_filter_iff fun i ↦ by
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]

/-! ### Reverse alternating words -/

/-- A word `u : Fin n → L` is **reverse alternating** when its descents are exactly the odd
positions `1, 3, 5, …` below `n - 1`. For distinct letters this means `u 0 < u 1 > u 2 < ⋯`. -/
def IsReverseAlternating (u : Fin n → L) : Prop :=
  descentSet u = {i ∈ Finset.range (n - 1) | Odd i}

/-- The definition of reverse alternating words, in terms of `descentSet`. -/
theorem isReverseAlternating_def {u : Fin n → L} :
    IsReverseAlternating u ↔ descentSet u = {i ∈ Finset.range (n - 1) | Odd i} := Iff.rfl

instance (u : Fin n → L) : Decidable (IsReverseAlternating u) :=
  decidable_of_iff _ isReverseAlternating_def.symm

/-- A word is reverse alternating exactly when, for every two consecutive positions `i` and `i + 1`,
its letters decrease from `i` to `i + 1` if and only if `i` is odd. -/
theorem isReverseAlternating_iff {u : Fin n → L} :
    IsReverseAlternating u ↔ ∀ i (h : i + 1 < n), u ⟨i + 1, h⟩ < u ⟨i, by omega⟩ ↔ Odd i := by
  simp only [isReverseAlternating_def, Finset.ext_iff, mem_descentSet, Finset.mem_filter,
    Finset.mem_range]
  exact forall_congr' fun i ↦ by grind

/-- A word with at most one letter is reverse alternating. -/
theorem isReverseAlternating_of_le_one (hn : n ≤ 1) (u : Fin n → L) : IsReverseAlternating u :=
  isReverseAlternating_iff.2 fun i h ↦ by omega

/-- Relabeling the letters along a strictly monotone map does not change whether a word is reverse
alternating. -/
theorem _root_.StrictMono.isReverseAlternating_comp_iff {L L' : Type*} [LinearOrder L]
    [Preorder L'] [DecidableLT L'] {f : L → L'} (hf : StrictMono f) {u : Fin n → L} :
    IsReverseAlternating (f ∘ u) ↔ IsReverseAlternating u := by
  rw [isReverseAlternating_def, isReverseAlternating_def, hf.descentSet_comp]

/-- A word is reverse alternating exactly when its standardization is. -/
@[simp]
theorem isReverseAlternating_standardize {L : Type*} [LinearOrder L] {u : Fin n → L} :
    IsReverseAlternating (Tuple.standardize u) ↔ IsReverseAlternating u := by
  rw [isReverseAlternating_def, isReverseAlternating_def, descentSet_standardize]

/-- A word of length `n` is reverse alternating exactly when its descent positions, counted from
`1`, are the even numbers in `{1, …, n - 1}`. -/
theorem isReverseAlternating_iff_descentSubset_eq {u : Fin n → L} :
    IsReverseAlternating u ↔ descentSubset u = {s ∈ Finset.Icc 1 (n - 1) | Even s} :=
  isReverseAlternating_def.trans <| descentSet_eq_filter_iff fun i ↦ by
    rw [Nat.even_add_one, Nat.not_even_iff_odd]

/-- A word with distinct letters is reverse alternating for the reversed order of the letters
exactly when it is alternating. -/
theorem isReverseAlternating_toDual_comp {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hu : Function.Injective u) :
    IsReverseAlternating (OrderDual.toDual ∘ u) ↔ IsAlternating u := by
  have h : {i ∈ Finset.range (n - 1) | Odd i} =
      Finset.range (n - 1) \ {i ∈ Finset.range (n - 1) | Even i} := by
    simp only [← Nat.not_even_iff_odd, Finset.filter_not]
  rw [isReverseAlternating_def, isAlternating_def, descentSet_toDual_comp hu, h,
    sdiff_right_inj (descentSet_subset_range u) (Finset.filter_subset _ _)]

/-- A word with distinct letters is alternating for the reversed order of the letters exactly when
it is reverse alternating. -/
theorem isAlternating_toDual_comp {L : Type*} [LinearOrder L] {u : Fin n → L}
    (hu : Function.Injective u) :
    IsAlternating (OrderDual.toDual ∘ u) ↔ IsReverseAlternating u := by
  have h : {i ∈ Finset.range (n - 1) | Even i} =
      Finset.range (n - 1) \ {i ∈ Finset.range (n - 1) | Odd i} := by
    simp only [← Nat.not_odd_iff_even, Finset.filter_not]
  rw [isReverseAlternating_def, isAlternating_def, descentSet_toDual_comp hu, h,
    sdiff_right_inj (descentSet_subset_range u) (Finset.filter_subset _ _)]

end TauCeti
