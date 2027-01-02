/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Triangle

import TauCeti.Combinatorics.Young.Schensted.Growth
import TauCeti.Combinatorics.Young.Schensted.Reversal
import TauCeti.Combinatorics.Young.Schensted.Standardize
import TauCeti.Data.List.OfFn

/-!
# The shape of the reverse complement of a word

Replace the letters of a word by their images under a strictly decreasing map, and read the result
backwards. The new word has the same shape as the old one
(`List.wordShape_reverse_map_of_strictAntiOn`). More generally, the map may identify letters, if
equal images come from letters that weakly increase from left to right
(`List.wordShape_reverse_map`).

For the map `x ↦ n - 1 - x` and a word with letters `0, …, n - 1` the new word is the *reverse
complement*. Its letters in `[k, j)` come from the letters of the word in `[n - j, n - k)`. So its
triangle of shapes is the triangle of the word reflected in its axis of symmetry
(`List.shapeTriangle_reverse_map_sub`).

For a permutation `σ` of `Fin n` the reverse complement is the word of
`Fin.revPerm * σ * Fin.revPerm` (`Equiv.Perm.wordShape_ofFn_revPerm_mul_mul_revPerm`). The proof in
this case combines three facts: a permutation and its inverse have the same shape, reversing the
word of a permutation transposes its shape, and inversion turns the complement of the letters into
the reversal of the word. Standardization reduces every word to this case. Reversal alone and
complementation alone need not transpose the shape when letters are repeated: the reversal and the
complement of the word `0 0` are again constant words, so all three shapes are rows.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999), Appendix 1
  by S. Fomin, pp. 427--428.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. In
  `EnumerativeCombinatorics/YoungTableau/Evacuation/PermSharpRSK.lean`,
  `EnumerativeCombinatorics.maxIncUnionLength_reverse_map` says that the reverse complement has the
  same Greene invariants, from which the shapes of words with distinct letters are compared there,
  and `EnumerativeCombinatorics.filter_lt_reverse_map` finds the letters less than `j` of the
  reverse complement. The proof here does not use Greene's theorem.
-/

public section

namespace List

open TauCeti

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- **The reverse complement of a permutation has the same shape as the permutation.** The word of
`Fin.revPerm * σ * Fin.revPerm` is that of `σ` with each letter `x` replaced by `n - 1 - x`, read
backwards. -/
@[simp↓]
theorem _root_.Equiv.Perm.wordShape_ofFn_revPerm_mul_mul_revPerm {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (ofFn (Fin.revPerm * σ * Fin.revPerm : Equiv.Perm (Fin n))).wordShape =
      (ofFn σ).wordShape := by
  have hrev (τ : Equiv.Perm (Fin n)) :
      (ofFn (τ * Fin.revPerm : Equiv.Perm (Fin n))).wordShape = (ofFn τ).wordShape.transpose := by
    rw [Equiv.Perm.ofFn_mul_revPerm, (nodup_ofFn.mpr τ.injective).wordShape_reverse]
  have hinv : (Fin.revPerm * σ)⁻¹ = σ⁻¹ * Fin.revPerm := by
    rw [mul_inv_rev, Equiv.Perm.inv_def Fin.revPerm, Fin.revPerm_symm]
  rw [hrev, ← Equiv.Perm.wordShape_ofFn_inv, hinv, hrev, YoungDiagram.transpose_transpose,
    Equiv.Perm.wordShape_ofFn_inv]

/-- **Reversing the order of the letters and the direction of reading does not change the shape of a
word.** The map `f` has to reverse the comparison `a ≤ b` of each letter `a` with each later letter
`b`. It may send different letters to the same letter if they weakly increase from left to right. -/
theorem wordShape_reverse_map {f : α → β} {w : List α}
    (hf : w.Pairwise fun a b => f b ≤ f a ↔ a ≤ b) :
    (w.map f).reverse.wordShape = w.wordShape := by
  obtain ⟨n, v, rfl⟩ : ∃ (n : ℕ) (v : Fin n → α), ofFn v = w := ⟨_, w.get, ofFn_get w⟩
  rw [pairwise_ofFn] at hf
  have hstd : Tuple.standardize ((f ∘ v) ∘ Fin.rev) =
      Fin.revPerm * Tuple.standardize v * Fin.revPerm := by
    rw [← Tuple.standardize_coe (Fin.revPerm * Tuple.standardize v * Fin.revPerm),
      Tuple.standardize_eq_standardize_iff]
    intro x y hxy
    simp [hf (Fin.rev_lt_rev.mpr hxy),
      Tuple.standardize_le_standardize_iff (Fin.rev_le_rev.mpr hxy.le)]
  rw [map_ofFn, reverse_ofFn, ← wordShape_ofFn_standardize, hstd,
    Equiv.Perm.wordShape_ofFn_revPerm_mul_mul_revPerm, wordShape_ofFn_standardize]

/-- **The reverse complement of a word has the same shape as the word**: replacing the letters by
their images under a map that is strictly decreasing on them, and reading the result backwards,
does not change the shape. -/
theorem wordShape_reverse_map_of_strictAntiOn {f : α → β} {w : List α}
    (hf : StrictAntiOn f {a | a ∈ w}) : (w.map f).reverse.wordShape = w.wordShape :=
  wordShape_reverse_map <| pairwise_of_forall_mem_list fun _ ha _ hb => hf.le_iff_ge hb ha

/-- **The reverse complement reflects the triangle of shapes**: if all letters of a word are less
than `n`, the diagram at `(k, j)` of the word with letters `n - 1 - x`, read backwards, is the
diagram at `(n - j, n - k)` of the word. -/
theorem shapeTriangle_reverse_map_sub {w : List ℕ} {n : ℕ} (hw : ∀ x ∈ w, x < n) (k j : ℕ) :
    (w.map (n - 1 - ·)).reverse.shapeTriangle k j = w.shapeTriangle (n - j) (n - k) := by
  rw [shapeTriangle_def, shapeTriangle_def, filter_reverse, filter_map,
    wordShape_reverse_map_of_strictAntiOn]
  · refine congrArg wordShape (filter_congr fun x hx => ?_)
    have := hw x hx
    simp only [Function.comp_apply, decide_eq_decide]
    omega
  · intro x _ y hy hxy
    have := hw y (mem_of_mem_filter hy)
    dsimp only
    omega

end List
