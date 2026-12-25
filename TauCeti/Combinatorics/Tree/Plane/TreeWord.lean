/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Combinatorics.Words.VeryPure

/-!
# Tree words and their circular decoding

Give a word `w` of natural numbers the *height* `h(w) = ∑ (a - 1)`, summed over its letters
(`List.wordHeight`), so that `h` is additive under concatenation and the Łukasiewicz path of `w` at
time `j` is the height of the prefix of length `j`. A *tree word* is a word of height `-1` all of
whose proper prefixes have height at least `0`. The tree words are the depth-first words of plane
trees, and the concatenations `treeWords∗` of tree words are the depth-first words of plane forests.

This file proves that forest words decode uniquely, on a line and on a circle. The word of a
forest of `k` trees has height `-k`, and the end of its `i`-th tree is the first time at which the
prefix heights reach `-i`. If `uv` and `vu` are both words of forests, so are `u` and `v`: a cyclic
cut that produces another forest word falls between two trees. This is the hypothesis under which
the rotations of the words of forests can be counted.

## Main definitions

* `List.wordHeight`: the height `∑ (a - 1)` of a word.
* `TauCeti.treeWords`: the language of tree words.

## Main statements

* `TauCeti.isForestCode_iff_mem_kstar_treeWords`: the forest codes for `k` are the products of tree
  words of height `-k`.
* `TauCeti.mem_kstar_treeWords_iff_forall_lt`: a word is a product of tree words exactly when every
  proper prefix has greater height than the whole word.
* `TauCeti.isUniquelyDecodable_treeWords`: a product of tree words has only one factorization.
* `TauCeti.lukasiewiczPath_flatten_length_flatten_take` and
  `TauCeti.neg_lt_lukasiewiczPath_flatten`: the end of the `i`-th factor is the first time at which
  the Łukasiewicz path reaches `-i`.
* `TauCeti.isVeryPure_treeWords`: the tree words are very pure. In particular, by
  `Language.IsVeryPure.mem_kstar_of_append_mem`, if `uv` and `vu` are products of tree words, then
  so are `u` and `v`.
* `TauCeti.isVeryPure_comap_val_treeWords`: the same over the finite alphabets `Fin M`.
* `TauCeti.exists_rotate_mem_kstar_treeWords_iff`: a word has a rotation, by less than its
  length, that is a product of tree words exactly when its height is negative.
* `TauCeti.exists_isForestCode_isRotated_iff`: for `k ≥ 1`, the rotations of the words of forests of
  `k` trees are the words of height `-k`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd edition, Cambridge University Press
  (2023), §5.3, Lemmas 5.3.6, 5.3.7 and 5.3.9.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §I.5.3, pp. 74–76.
-/

public section

open scoped Computability

namespace List

/-! ### The height of a word -/

/-- The height `∑ (a - 1)` of a word of natural numbers, summed over its letters `a`. -/
def wordHeight (w : List ℕ) : ℤ :=
  (w.map fun a : ℕ ↦ (a : ℤ) - 1).sum

theorem wordHeight_def (w : List ℕ) : w.wordHeight = (w.map fun a : ℕ ↦ (a : ℤ) - 1).sum := by
  rw [wordHeight]

@[simp] theorem wordHeight_nil : ([] : List ℕ).wordHeight = 0 := by
  simp [wordHeight_def]

@[simp] theorem wordHeight_cons (a : ℕ) (w : List ℕ) :
    (a :: w).wordHeight = (a : ℤ) - 1 + w.wordHeight := by
  simp [wordHeight_def]

@[simp] theorem wordHeight_append (u v : List ℕ) :
    (u ++ v).wordHeight = u.wordHeight + v.wordHeight := by
  simp [wordHeight_def]

/-- The Łukasiewicz path at time `j` is the height of the prefix of length `j`. -/
theorem lukasiewiczPath_eq_wordHeight_take (w : List ℕ) (j : ℕ) :
    w.lukasiewiczPath j = (w.take j).wordHeight := by
  rw [lukasiewiczPath_def, wordHeight_def]

/-- The Łukasiewicz path ends at the height of the word. -/
theorem lukasiewiczPath_length_eq_wordHeight (w : List ℕ) :
    w.lukasiewiczPath w.length = w.wordHeight := by
  rw [lukasiewiczPath_eq_wordHeight_take, take_length]

/-- The height of a word is the sum of its letters minus its length. -/
theorem wordHeight_eq_sum_sub_length (w : List ℕ) : w.wordHeight = (w.sum : ℤ) - w.length := by
  rw [← lukasiewiczPath_length_eq_wordHeight, lukasiewiczPath_length]

/-- Permuted words have the same height. -/
theorem Perm.wordHeight_eq {u v : List ℕ} (h : u ~ v) : u.wordHeight = v.wordHeight := by
  rw [wordHeight_def, wordHeight_def, (h.map _).sum_eq]

/-- Rotated words have the same height. -/
theorem IsRotated.wordHeight_eq {u v : List ℕ} (h : u ~r v) : u.wordHeight = v.wordHeight :=
  h.perm.wordHeight_eq

@[simp] theorem wordHeight_rotate (w : List ℕ) (i : ℕ) :
    (w.rotate i).wordHeight = w.wordHeight :=
  IsRotated.wordHeight_eq (IsRotated.symm ⟨i, rfl⟩)

/-- A forest code for `k` is a word of height `-k` all of whose proper prefixes have greater
height. -/
theorem isForestCode_iff_wordHeight {w : List ℕ} {k : ℕ} :
    w.IsForestCode k ↔ (∀ j < w.length, -(k : ℤ) < (w.take j).wordHeight) ∧ w.wordHeight = -k := by
  rw [isForestCode_iff, lukasiewiczPath_length_eq_wordHeight]
  simp only [lukasiewiczPath_eq_wordHeight_take]

/-- A forest code for `k` has height `-k`. -/
theorem IsForestCode.wordHeight_eq {w : List ℕ} {k : ℕ} (h : w.IsForestCode k) :
    w.wordHeight = -k :=
  (isForestCode_iff_wordHeight.1 h).2

end List

namespace TauCeti

/-! ### Tree words and their products -/

/-- The language of *tree words*: the words of height `-1` all of whose proper prefixes have height
at least `0`. -/
def treeWords : Language ℕ :=
  {w | w.wordHeight = -1 ∧ ∀ j < w.length, 0 ≤ (w.take j).wordHeight}

theorem mem_treeWords_iff {w : List ℕ} :
    w ∈ treeWords ↔ w.wordHeight = -1 ∧ ∀ j < w.length, 0 ≤ (w.take j).wordHeight :=
  Iff.rfl

/-- The tree words are the forest codes for `1`. -/
theorem mem_treeWords_iff_isForestCode {w : List ℕ} : w ∈ treeWords ↔ w.IsForestCode 1 := by
  rw [mem_treeWords_iff, List.isForestCode_iff_wordHeight, and_comm]
  refine and_congr (forall₂_congr fun j _ ↦ ?_) (by simp)
  push_cast
  omega

/-- The tree words are the depth-first words of the plane trees. -/
theorem range_planeTree_degrees_eq_treeWords :
    Set.range (PlaneTree.degrees : PlaneTree Unit → List ℕ) = treeWords := by
  rw [PlaneTree.range_degrees]
  exact Set.ext fun _ ↦ mem_treeWords_iff_isForestCode.symm

@[simp] theorem nil_notMem_treeWords : [] ∉ treeWords := by
  simp [mem_treeWords_iff]

/-- The first letter of a tree word: `k :: v` is a tree word exactly when `v` is the word of a
forest of `k` trees. -/
@[simp] theorem cons_mem_treeWords_iff {k : ℕ} {v : List ℕ} :
    k :: v ∈ treeWords ↔ v.IsForestCode k := by
  simpa using mem_treeWords_iff_isForestCode (w := k :: v)

/-- A list of tree words is the list of the depth-first words of the trees of a plane forest. -/
theorem exists_map_planeTree_degrees_eq {L : List (List ℕ)} (hL : ∀ b ∈ L, b ∈ treeWords) :
    ∃ f : PlaneForest Unit, f.map PlaneTree.degrees = L :=
  (Set.range_list_map PlaneTree.degrees).ge (by rwa [range_planeTree_degrees_eq_treeWords])

/-- The concatenation of `k` tree words is a forest code for `k`. -/
theorem isForestCode_flatten {L : List (List ℕ)} (hL : ∀ b ∈ L, b ∈ treeWords) :
    L.flatten.IsForestCode L.length := by
  obtain ⟨f, rfl⟩ := exists_map_planeTree_degrees_eq hL
  rw [← List.flatMap_def, ← PlaneForest.degrees_eq_flatMap, List.length_map]
  exact f.isForestCode_degrees

/-- A forest code for `k` is a concatenation of `k` tree words. -/
theorem _root_.List.IsForestCode.exists_eq_flatten {w : List ℕ} {k : ℕ} (h : w.IsForestCode k) :
    ∃ L : List (List ℕ), L.length = k ∧ (∀ b ∈ L, b ∈ treeWords) ∧ w = L.flatten :=
  ⟨w.toPlaneForest.map PlaneTree.degrees, by simp [h.length_toPlaneForest],
    List.forall_mem_map.2 fun t _ ↦ mem_treeWords_iff_isForestCode.2 t.isForestCode_degrees, by
    rw [← List.flatMap_def, ← PlaneForest.degrees_eq_flatMap, h.degrees_toPlaneForest]⟩

/-- The products of tree words are the forest codes, the empty word included. -/
theorem mem_kstar_treeWords_iff {w : List ℕ} : w ∈ treeWords∗ ↔ ∃ k, w.IsForestCode k := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    exact ⟨_, isForestCode_flatten hL⟩
  · rintro ⟨k, h⟩
    obtain ⟨L, -, hL, rfl⟩ := h.exists_eq_flatten
    exact Language.join_mem_kstar hL

/-- A word is the word of a forest of `k` trees exactly when it is a product of tree words and has
height `-k`. -/
theorem isForestCode_iff_mem_kstar_treeWords {w : List ℕ} {k : ℕ} :
    w.IsForestCode k ↔ w ∈ treeWords∗ ∧ w.wordHeight = -k := by
  refine ⟨fun h ↦ ⟨mem_kstar_treeWords_iff.2 ⟨k, h⟩, h.wordHeight_eq⟩, fun ⟨h, hk⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_kstar_treeWords_iff.1 h
  obtain rfl : m = k := by have := hm.wordHeight_eq; omega
  exact hm

/-- The products of tree words are the depth-first words of the plane forests. -/
theorem range_planeForest_degrees_eq_kstar_treeWords :
    Set.range (PlaneForest.degrees : PlaneForest Unit → List ℕ) = treeWords∗ := by
  refine Set.ext fun w ↦ Iff.trans ?_ mem_kstar_treeWords_iff.symm
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, f.isForestCode_degrees⟩
  · rintro ⟨k, h⟩
    exact ⟨_, h.degrees_toPlaneForest⟩

/-- **The prefix criterion.** A word is a product of tree words exactly when every proper prefix has
greater height than the whole word. -/
theorem mem_kstar_treeWords_iff_forall_lt {w : List ℕ} :
    w ∈ treeWords∗ ↔ ∀ j < w.length, w.wordHeight < (w.take j).wordHeight := by
  constructor
  · intro h j hj
    obtain ⟨k, hk⟩ := mem_kstar_treeWords_iff.1 h
    rw [hk.wordHeight_eq]
    exact (List.isForestCode_iff_wordHeight.1 hk).1 j hj
  · intro h
    have hle : w.wordHeight ≤ 0 := by
      rcases w.length.eq_zero_or_pos with hw | hw
      · simp [List.length_eq_zero_iff.1 hw]
      · simpa using (h 0 hw).le
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hle
    exact mem_kstar_treeWords_iff.2
      ⟨k, List.isForestCode_iff_wordHeight.2 ⟨fun j hj ↦ hk ▸ h j hj, hk⟩⟩

/-! ### Unique decoding -/

/-- **Unique decoding.** A word has at most one factorization into tree words. -/
theorem isUniquelyDecodable_treeWords : InformationTheory.IsUniquelyDecodable treeWords := by
  intro L₁ L₂ h₁ h₂ h
  obtain ⟨f₁, rfl⟩ := exists_map_planeTree_degrees_eq h₁
  obtain ⟨f₂, rfl⟩ := exists_map_planeTree_degrees_eq h₂
  rw [← List.flatMap_def, ← List.flatMap_def, ← PlaneForest.degrees_eq_flatMap,
    ← PlaneForest.degrees_eq_flatMap] at h
  rw [PlaneForest.degrees_injective h]

/-- In a product `b₁ ⋯ b_k` of tree words, the Łukasiewicz path equals `-i` at the end of
`b_i`. -/
theorem lukasiewiczPath_flatten_length_flatten_take {L : List (List ℕ)}
    (hL : ∀ b ∈ L, b ∈ treeWords) {i : ℕ} (hi : i ≤ L.length) :
    L.flatten.lukasiewiczPath (L.take i).flatten.length = -i := by
  obtain ⟨f, rfl⟩ := exists_map_planeTree_degrees_eq hL
  simpa only [← List.map_take, ← List.flatMap_def, ← PlaneForest.degrees_eq_flatMap,
    PlaneForest.length_degrees] using f.lukasiewiczPath_degrees_size_take (by simpa using hi)

/-- In a product `b₁ ⋯ b_k` of tree words, the Łukasiewicz path stays above `-i` before the end of
`b_i`. Together with `TauCeti.lukasiewiczPath_flatten_length_flatten_take`, for `i ≤ k` the end of
`b_i` is the first time at which the path reaches `-i`. -/
theorem neg_lt_lukasiewiczPath_flatten {L : List (List ℕ)} (hL : ∀ b ∈ L, b ∈ treeWords)
    {i j : ℕ} (hj : j < (L.take i).flatten.length) : -(i : ℤ) < L.flatten.lukasiewiczPath j := by
  obtain ⟨f, rfl⟩ := exists_map_planeTree_degrees_eq hL
  simp only [← List.map_take, ← List.flatMap_def, ← PlaneForest.degrees_eq_flatMap,
    PlaneForest.length_degrees] at hj ⊢
  exact f.neg_lt_lukasiewiczPath_degrees hj

/-! ### Cyclic cuts and rotations -/

/-- A suffix of a product of tree words is a product of tree words. -/
theorem mem_kstar_treeWords_of_append_mem_right {u v : List ℕ} (h : u ++ v ∈ treeWords∗) :
    v ∈ treeWords∗ := by
  rw [mem_kstar_treeWords_iff_forall_lt] at h ⊢
  intro j hj
  simpa [List.take_length_add_append] using h (u.length + j) (by simpa using hj)

/-- The tree words are very pure: they freely generate their products, and a rotation of a product
of tree words that is again such a product starts at the beginning of a factor. -/
theorem isVeryPure_treeWords : treeWords.IsVeryPure :=
  Language.isVeryPure_iff.2
    ⟨isUniquelyDecodable_treeWords, fun _ _ huv hvu ↦
      ⟨mem_kstar_treeWords_of_append_mem_right hvu,
        mem_kstar_treeWords_of_append_mem_right huv⟩⟩

/-- If `uv` and `vu` are both products of tree words, then so are `u` and `v`. -/
theorem mem_kstar_treeWords_of_append_mem {u v : List ℕ} (huv : u ++ v ∈ treeWords∗)
    (hvu : v ++ u ∈ treeWords∗) : u ∈ treeWords∗ ∧ v ∈ treeWords∗ :=
  isVeryPure_treeWords.mem_kstar_of_append_mem huv hvu

/-- The tree words with all letters smaller than `M`, read as words over the finite alphabet
`Fin M`, are very pure. -/
theorem isVeryPure_comap_val_treeWords (M : ℕ) :
    (Language.comap (Fin.val : Fin M → ℕ) treeWords).IsVeryPure :=
  isVeryPure_treeWords.comap _

/-- The image under `Fin.val` of the tree words over the finite alphabet `Fin M` is the set of tree
words all of whose letters are smaller than `M`. -/
theorem map_val_comap_val_treeWords (M : ℕ) :
    Language.map (Fin.val : Fin M → ℕ) (Language.comap Fin.val treeWords) =
      {w | w ∈ treeWords ∧ ∀ a ∈ w, a < M} := by
  rw [Language.map_comap]
  ext w
  constructor
  · rintro ⟨hw, hr⟩
    refine ⟨hw, fun a ha ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hr a ha
    exact i.isLt
  · rintro ⟨hw, hr⟩
    exact ⟨hw, fun a ha ↦ ⟨⟨a, hr a ha⟩, rfl⟩⟩

/-- A word of height `-k`, `k ≥ 1`, has a rotation that is the word of a forest of `k` trees. -/
theorem exists_isForestCode_rotate {w : List ℕ} {k : ℕ} (hk : k ≠ 0) (hw : w.wordHeight = -k) :
    ∃ i < w.length, (w.rotate i).IsForestCode k := by
  have hcard := List.card_filter_isForestCode_rotate (w := w) (r := k) (by
    rwa [← List.lukasiewiczPath_length_eq_neg_iff, List.lukasiewiczPath_length_eq_wordHeight])
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard ▸ Nat.pos_of_ne_zero hk)
  exact ⟨i, by simpa using hi⟩

/-- A word `w` has a rotation by some `i < |w|` that is a product of tree words exactly when its
height is negative. The bound on `i` excludes the empty word, which is a product of tree words of
height `0`. -/
theorem exists_rotate_mem_kstar_treeWords_iff {w : List ℕ} :
    (∃ i < w.length, w.rotate i ∈ treeWords∗) ↔ w.wordHeight < 0 := by
  constructor
  · rintro ⟨i, hlt, hi⟩
    simpa using mem_kstar_treeWords_iff_forall_lt.1 hi 0 (by simpa using Nat.zero_lt_of_lt hlt)
  · intro h
    obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h.le
    obtain ⟨i, hi, hcode⟩ := exists_isForestCode_rotate (by omega) hk
    exact ⟨i, hi, mem_kstar_treeWords_iff.2 ⟨k, hcode⟩⟩

/-- For `k ≥ 1`, the rotations of the words of forests of `k` trees are exactly the words of
height `-k`. -/
theorem exists_isForestCode_isRotated_iff {w : List ℕ} {k : ℕ} (hk : k ≠ 0) :
    (∃ u : List ℕ, u.IsForestCode k ∧ u ~r w) ↔ w.wordHeight = -k := by
  constructor
  · rintro ⟨u, hu, huw⟩
    rw [← huw.wordHeight_eq, hu.wordHeight_eq]
  · intro h
    obtain ⟨i, -, hi⟩ := exists_isForestCode_rotate hk h
    exact ⟨_, hi, List.IsRotated.symm ⟨i, rfl⟩⟩

end TauCeti
