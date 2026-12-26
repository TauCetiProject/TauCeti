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
`0, 2, 4, …` below `n - 1`. For a word with distinct letters this means
`u 0 > u 1 < u 2 > u 3 < ⋯`.

## Main definitions

* `TauCeti.IsAlternating u`: the descents of `u` are exactly the even positions below `n - 1`.

## Main results

* `TauCeti.isAlternating_iff`: the letters at the positions `i` and `i + 1` decrease exactly when
  `i` is even.
* `StrictMono.isAlternating_comp_iff`, `TauCeti.isAlternating_standardize`: relabeling the letters
  along a strictly monotone map and standardizing do not change whether a word is alternating.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, p. 39, and §1.6.1,
  p. 54.
* `TauCeti.isAlternating_iff` is the definition `IsAlternating` in
  `EnumerativeCombinatorics/Definitions.lean` of AxiomMath/EnumerativeCombinatorics by Colin Defant
  (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa.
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

end TauCeti
