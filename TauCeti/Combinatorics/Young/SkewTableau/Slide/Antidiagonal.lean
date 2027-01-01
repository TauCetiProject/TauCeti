/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Slide.Rectification
public import TauCeti.Combinatorics.Young.Staircase

/-!
# The antidiagonal tableau of a word

A word `w` of `n` natural numbers can be written along an antidiagonal, from the bottom left to the
top right. This is a tableau of skew shape `(n, n - 1, …, 1) / (n - 1, …, 1, 0)`, the
**antidiagonal tableau** of `w`. No two of its cells lie in one row or one column, so the letters
are arbitrary, and the Knuth reading word of the tableau is `w`. For example, the antidiagonal
tableau of `1 0 2` is

```text
· · 2
· 0
1
```

So every such word is the Knuth reading word of a skew tableau, and what is known about the slides
of skew tableaux applies to words: the rectification of the antidiagonal tableau of `w` is the
insertion tableau of `w`, which is thus computed by jeu de taquin, and two words are Knuth
equivalent exactly when their antidiagonal tableaux are jeu de taquin equivalent.

The staircase `(n - 1, …, 1, 0)` is `(⊥ : YoungDiagram).addStaircase n`.

## Main definitions

* `List.antidiagonalTableau`: the antidiagonal tableau of a word.

## Main results

* `List.knuthReadingWord_antidiagonalTableau`: the Knuth reading word of the antidiagonal tableau
  of `w` is `w`.
* `List.robinsonSchensted_fst_eq_rectify_antidiagonalTableau`: the insertion tableau of `w` is the
  rectification of its antidiagonal tableau.
* `List.jdtEquiv_antidiagonalTableau_iff`: words are Knuth equivalent exactly when their
  antidiagonal tableaux are jeu de taquin equivalent.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Corollary A1.2.6, p. 422.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The tableau is
  `EnumerativeCombinatorics.antidiagonalOfPerm` in `EnumerativeCombinatorics/Definitions.lean`, and
  the reading word and the rectification are
  `EnumerativeCombinatorics.readingWord_antidiagonalOfPerm` and
  `EnumerativeCombinatorics.rectify_antidiagonalOfPerm` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/Rectify.lean`, there for permutations.
-/

public section

namespace List

open TauCeti TauCeti.SkewSemistandardYoungTableau

/-- The **antidiagonal tableau** of a word `w` with `n` letters: the tableau of skew shape
`(n, n - 1, …, 1) / (n - 1, …, 1, 0)` with the letter `w[k]` in the cell `(n - 1 - k, k)`. -/
def antidiagonalTableau (w : List ℕ) :
    SkewSemistandardYoungTableau ((⊥ : YoungDiagram).addStaircase w.length)
      ((⊥ : YoungDiagram).addStaircase (w.length + 1)) where
  entry i j := if i + j + 1 = w.length then w.getD j 0 else 0
  le := fun c hc => by
    have := YoungDiagram.mem_addStaircase_bot.mp hc
    exact YoungDiagram.mem_addStaircase_bot.mpr (by omega)
  row_weak' _ h₁ h₂ := by
    rw [YoungDiagram.mem_addStaircase_bot] at h₁ h₂
    omega
  col_strict' _ h₁ h₂ := by
    rw [YoungDiagram.mem_addStaircase_bot] at h₁ h₂
    omega
  zeros_inner' h := ite_eq_right (YoungDiagram.mem_addStaircase_bot.mp h).ne
  zeros' h := ite_eq_right fun h' => h (YoungDiagram.mem_addStaircase_bot.mpr (by omega))

/-- The entries of the antidiagonal tableau of a word, on and off the antidiagonal. -/
@[grind =]
theorem antidiagonalTableau_apply (w : List ℕ) (i j : ℕ) :
    w.antidiagonalTableau i j = if i + j + 1 = w.length then w.getD j 0 else 0 := (rfl)

/-- The antidiagonal tableau of a word with `n` letters has the letter at position `k` of the word
in the cell `(n - 1 - k, k)`. -/
@[simp]
theorem antidiagonalTableau_apply_length_sub (w : List ℕ) {k : ℕ} (hk : k < w.length) :
    w.antidiagonalTableau (w.length - 1 - k) k = w[k] := by
  grind

/-- Row `i` of the antidiagonal tableau of a word consists of letter `i` of the reversed word; below
the last row there is no letter. -/
@[simp]
theorem rowKnuthReadingWord_antidiagonalTableau (w : List ℕ) (i : ℕ) :
    w.antidiagonalTableau.rowKnuthReadingWord i = w.reverse[i]?.toList := by
  rw [rowKnuthReadingWord_def, rowSegment_def]
  rcases lt_or_ge i w.length with hi | hi
  · have hrow : w.length - i = w.length - 1 - i + 1 := by omega
    have hcell : w.antidiagonalTableau i (w.length - 1 - i) = w[w.length - 1 - i] := by
      grind
    simp [hi, hrow, hcell, getElem_reverse]
  · simp [hi, Ico.eq_nil_of_le]

/-- Row `i` of the antidiagonal tableau of a word has at most one letter, so it reads the same from
right to left. -/
@[simp]
theorem rowReadingWord_antidiagonalTableau (w : List ℕ) (i : ℕ) :
    w.antidiagonalTableau.rowReadingWord i = w.reverse[i]?.toList := by
  rw [← reverse_rowKnuthReadingWord, rowKnuthReadingWord_antidiagonalTableau]
  cases w.reverse[i]? <;> simp

/-- **The Knuth reading word of the antidiagonal tableau of a word is the word.** -/
@[simp]
theorem knuthReadingWord_antidiagonalTableau (w : List ℕ) :
    w.antidiagonalTableau.knuthReadingWord = w := by
  have h := filterMap_range_getElem? (xs := w.reverse)
  rw [length_reverse] at h
  calc w.antidiagonalTableau.knuthReadingWord
      = (range w.length).reverse.filterMap (w.reverse[·]?) := by
        rw [← flatMap_reverse_range_eq_knuthReadingWord _ (n := w.length) (by simp),
          funext w.rowKnuthReadingWord_antidiagonalTableau, filterMap_eq_flatMap_toList]
    _ = w := by rw [filterMap_reverse, h, reverse_reverse]

/-- The Littlewood--Richardson reading word of the antidiagonal tableau of a word is the reversed
word. -/
@[simp]
theorem readingWord_antidiagonalTableau (w : List ℕ) :
    w.antidiagonalTableau.readingWord = w.reverse := by
  rw [← reverse_knuthReadingWord, knuthReadingWord_antidiagonalTableau]

/-- The antidiagonal tableau of a word contains each letter as often as the word does. -/
@[simp]
theorem content_antidiagonalTableau (w : List ℕ) (k : ℕ) :
    w.antidiagonalTableau.content k = w.count k := by
  rw [← count_knuthReadingWord, knuthReadingWord_antidiagonalTableau]

/-- **The insertion tableau of a word is the rectification of its antidiagonal tableau**: the rows
of the two are the same. -/
theorem robinsonSchensted_fst_eq_rectify_antidiagonalTableau (w : List ℕ) :
    (robinsonSchensted w).1 = (range (w.antidiagonalTableau.rectify.1.colLen 0)).map
      w.antidiagonalTableau.rectify.2.rowKnuthReadingWord := by
  rw [← robinsonSchensted_knuthReadingWord_fst_eq_rectify, knuthReadingWord_antidiagonalTableau]

/-- The shape of the rectification of the antidiagonal tableau of a word is the shape of the
word. -/
@[simp]
theorem rectify_antidiagonalTableau_fst (w : List ℕ) :
    w.antidiagonalTableau.rectify.1 = w.wordShape := by
  rw [rectify_fst, knuthReadingWord_antidiagonalTableau]

/-- **Words are Knuth equivalent exactly when their antidiagonal tableaux are jeu de taquin
equivalent.** -/
@[simp]
theorem jdtEquiv_antidiagonalTableau_iff {u v : List ℕ} :
    JdtEquiv ⟨_, _, u.antidiagonalTableau⟩ ⟨_, _, v.antidiagonalTableau⟩ ↔ KnuthEquiv u v := by
  simp [jdtEquiv_iff_knuthEquiv]

end List
