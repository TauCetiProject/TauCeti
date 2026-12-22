/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Vertices of a BFZ double word

A double word is a list of letters in `I ⊕ I`, with `Sum.inl` positive and `Sum.inr` negative.
A vertex of colour `i` and level `n` lies immediately after the `n`-th letter of colour `i`,
counting both signs. The level-zero vertex of each colour is the initial boundary.

The prefix ending at a vertex recovers its order among the word letters and its signed
letter. Each initial boundary has empty prefix and represents a negative letter of its
own colour. Comparisons in the exchange matrix only involve the order of two vertices
when at least one lies in the actual word, so the boundaries need no order among themselves.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §2.2.
-/

public section

namespace List

variable {I : Type*} [DecidableEq I]

/-- Count letters of the given simple index, including both signs. -/
def bfzColorCount (w : List (I ⊕ I)) (i : I) : ℕ :=
  (w.map (Sum.elim id id)).count i

@[simp]
theorem bfzColorCount_nil (i : I) : ([] : List (I ⊕ I)).bfzColorCount i = 0 := by
  simp [bfzColorCount]

@[simp]
theorem bfzColorCount_cons (w : List (I ⊕ I)) (l : I ⊕ I) (i : I) :
    (l :: w).bfzColorCount i = w.bfzColorCount i + if Sum.elim id id l = i then 1 else 0 := by
  by_cases h : Sum.elim id id l = i <;> simp [bfzColorCount, h]

@[simp]
theorem bfzColorCount_append (u v : List (I ⊕ I)) (i : I) :
    (u ++ v).bfzColorCount i = u.bfzColorCount i + v.bfzColorCount i := by
  simp [bfzColorCount]

/-- Extending a prefix can only increase the number of letters of a given colour. -/
theorem bfzColorCount_le_of_prefix {u v : List (I ⊕ I)} (h : u <+: v) (i : I) :
    u.bfzColorCount i ≤ v.bfzColorCount i :=
  (h.map (Sum.elim id id)).count_le i

/-- At each colour the levels range from zero to the total number of letters of that colour. -/
@[ext]
structure BfzVertex (w : List (I ⊕ I)) where
  /-- The simple index of the vertex. -/
  color : I
  /-- The number of letters of this colour up to the vertex. -/
  level : ℕ
  /-- The word contains enough letters to reach this level. -/
  level_le : level ≤ w.bfzColorCount color

/-- The initial (level-zero) boundary vertex of colour `i` in `w`. -/
def bfzLeftBoundary (w : List (I ⊕ I)) (i : I) : w.BfzVertex :=
  ⟨i, 0, Nat.zero_le _⟩

@[simp]
theorem color_bfzLeftBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzLeftBoundary i).color = i := (rfl)

@[simp]
theorem level_bfzLeftBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzLeftBoundary i).level = 0 := (rfl)

/-- The final boundary vertex of colour `i` in `w`. -/
def bfzRightBoundary (w : List (I ⊕ I)) (i : I) : w.BfzVertex :=
  ⟨i, w.bfzColorCount i, le_rfl⟩

@[simp]
theorem color_bfzRightBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzRightBoundary i).color = i := (rfl)

@[simp]
theorem level_bfzRightBoundary (w : List (I ⊕ I)) (i : I) :
    (w.bfzRightBoundary i).level = w.bfzColorCount i := (rfl)

instance {w : List (I ⊕ I)} : DecidableEq w.BfzVertex := fun u v ↦
  decidable_of_iff (u.color = v.color ∧ u.level = v.level) BfzVertex.ext_iff.symm

instance (w : List (I ⊕ I)) [Fintype I] : Fintype w.BfzVertex :=
  Fintype.ofEquiv (Σ i : I, Fin (w.bfzColorCount i + 1))
    { toFun := fun ⟨i, n⟩ ↦ ⟨i, n, Nat.le_of_lt_succ n.isLt⟩
      invFun := fun v ↦ ⟨v.color, ⟨v.level, Nat.lt_succ_of_le v.level_le⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def takeThroughColor (i : I) : List (I ⊕ I) → ℕ → List (I ⊕ I)
  | _, 0 => []
  | [], _ + 1 => []
  | l :: w, n + 1 => l :: takeThroughColor i w (if Sum.elim id id l = i then n else n + 1)

private theorem takeThroughColor_prefix (w : List (I ⊕ I)) (i : I) (n : ℕ) :
    takeThroughColor i w n <+: w := by
  induction w generalizing n with
  | nil => cases n <;> simp [takeThroughColor]
  | cons l w ih => cases n <;> simp [takeThroughColor, ih]

private theorem bfzColorCount_takeThroughColor (w : List (I ⊕ I)) (i : I) {n : ℕ}
    (hn : n ≤ w.bfzColorCount i) : (takeThroughColor i w n).bfzColorCount i = n := by
  induction w generalizing n with
  | nil => simp_all [takeThroughColor]
  | cons l w ih =>
    cases n with
    | zero => simp [takeThroughColor]
    | succ n =>
      rw [bfzColorCount_cons] at hn
      by_cases hl : Sum.elim id id l = i
      · simp [takeThroughColor, hl, ih (n := n) (by simpa [hl] using hn)]
      · simp [takeThroughColor, hl, ih (n := n + 1) (by simpa [hl] using hn)]

private theorem length_takeThroughColor_le_of_le_count_take (w : List (I ⊕ I)) (i : I)
    {n m : ℕ} (h : n ≤ (w.take m).bfzColorCount i) :
    (takeThroughColor i w n).length ≤ m := by
  induction w generalizing n m with
  | nil => cases n <;> simp_all [takeThroughColor]
  | cons l w ih =>
    cases n with
    | zero => simp [takeThroughColor]
    | succ n =>
      cases m with
      | zero => simp at h
      | succ m =>
        rw [take_succ_cons, bfzColorCount_cons] at h
        by_cases hl : Sum.elim id id l = i
        · simp [takeThroughColor, hl, ih (n := n) (m := m) (by simpa [hl] using h)]
        · simp [takeThroughColor, hl, ih (n := n + 1) (m := m) (by simpa [hl] using h)]

namespace BfzVertex

variable {w : List (I ⊕ I)}

/-- The shortest prefix that contains as many letters of the vertex's colour as its level. -/
def wordPrefix (v : w.BfzVertex) : List (I ⊕ I) :=
  takeThroughColor v.color w v.level

/-- The vertex prefix is a prefix of the double word. -/
theorem wordPrefix_isPrefix (v : w.BfzVertex) : v.wordPrefix <+: w :=
  takeThroughColor_prefix w v.color v.level

@[simp]
theorem bfzColorCount_wordPrefix (v : w.BfzVertex) : v.wordPrefix.bfzColorCount v.color = v.level :=
  bfzColorCount_takeThroughColor w v.color v.level_le

/-- A prefix reaches the vertex exactly when it contains enough letters of that colour. -/
theorem wordPrefix_isPrefix_iff (v : w.BfzVertex) {p : List (I ⊕ I)} (hp : p <+: w) :
    v.wordPrefix <+: p ↔ v.level ≤ p.bfzColorCount v.color := by
  refine ⟨fun h ↦ v.bfzColorCount_wordPrefix ▸ bfzColorCount_le_of_prefix h _, fun h ↦ ?_⟩
  apply prefix_of_prefix_length_le v.wordPrefix_isPrefix hp
  apply length_takeThroughColor_le_of_le_count_take
  rwa [← prefix_iff_eq_take.mp hp]

@[simp]
theorem wordPrefix_eq_nil_iff (v : w.BfzVertex) : v.wordPrefix = [] ↔ v.level = 0 := by
  constructor
  · intro h
    simpa [h] using v.bfzColorCount_wordPrefix.symm
  · intro h
    exact (prefix_nil.mp ((v.wordPrefix_isPrefix_iff nil_prefix).mpr (by simp [h])))

/-- The vertex prefix is nonempty exactly when the vertex has positive level. -/
theorem wordPrefix_length_pos_iff (v : w.BfzVertex) :
    0 < v.wordPrefix.length ↔ 0 < v.level := by
  rw [List.length_pos_iff_ne_nil, ne_eq, wordPrefix_eq_nil_iff, Nat.pos_iff_ne_zero]

/-- The vertex at the end of a nonempty prefix, with level counted through its last letter. -/
def ofPrefix (p : List (I ⊕ I)) (l : I ⊕ I) (h : p ++ [l] <+: w) : w.BfzVertex :=
  ⟨Sum.elim id id l, p.bfzColorCount (Sum.elim id id l) + 1,
    by simpa using bfzColorCount_le_of_prefix h (Sum.elim id id l)⟩

@[simp]
theorem color_ofPrefix (p : List (I ⊕ I)) (l : I ⊕ I) (h : p ++ [l] <+: w) :
    (ofPrefix p l h).color = Sum.elim id id l := by
  rfl

@[simp]
theorem level_ofPrefix (p : List (I ⊕ I)) (l : I ⊕ I) (h : p ++ [l] <+: w) :
    (ofPrefix p l h).level = p.bfzColorCount (Sum.elim id id l) + 1 := by
  rfl

@[simp]
theorem wordPrefix_ofPrefix (p : List (I ⊕ I)) (l : I ⊕ I) (h : p ++ [l] <+: w) :
    (ofPrefix p l h).wordPrefix = p ++ [l] := by
  let v := ofPrefix p l h
  have hp : v.wordPrefix <+: p ++ [l] := (v.wordPrefix_isPrefix_iff h).mpr (by simp [v])
  by_contra hne
  have hlt : v.wordPrefix.length < (p ++ [l]).length :=
    lt_of_le_of_ne hp.length_le (fun he ↦ hne (hp.eq_of_length he))
  have hle : v.wordPrefix.length ≤ p.length := Nat.lt_succ_iff.mp (by simpa using hlt)
  have hc := (v.wordPrefix_isPrefix_iff ((prefix_append p [l]).trans h)).mp
    (prefix_of_prefix_length_le hp (prefix_append p [l]) hle)
  exact (Nat.not_succ_le_self _) hc

/-- The ending letter has the vertex's colour. At the initial boundary it is negative. -/
def letter (v : w.BfzVertex) : I ⊕ I :=
  v.wordPrefix.getLast?.getD (.inr v.color)

/-- At the initial boundary the letter is negative. -/
@[simp]
theorem letter_of_level_eq_zero (v : w.BfzVertex) (h : v.level = 0) :
    v.letter = Sum.inr v.color := by
  simp [letter, (v.wordPrefix_eq_nil_iff).mpr h]

@[simp]
theorem letter_ofPrefix (p : List (I ⊕ I)) (l : I ⊕ I) (h : p ++ [l] <+: w) :
    (ofPrefix p l h).letter = l := by
  simp [letter]

/-- A vertex with nonempty prefix ends at the last letter of its word prefix. -/
theorem letter_eq_getLast_wordPrefix (v : w.BfzVertex) (h : v.wordPrefix ≠ []) :
    v.letter = v.wordPrefix.getLast h := by
  simp [letter, getLast?_eq_some_getLast h]

/-- A positive-level vertex prefix splits into its initial part and ending letter. -/
theorem dropLast_wordPrefix_append_letter (v : w.BfzVertex) (h : 0 < v.level) :
    v.wordPrefix.dropLast ++ [v.letter] = v.wordPrefix := by
  have hne : v.wordPrefix ≠ [] := by simp [h.ne']
  rw [v.letter_eq_getLast_wordPrefix hne, dropLast_append_getLast hne]

/-- A nonempty vertex prefix ends in a letter of the vertex's colour. -/
theorem color_eq_of_getLast?_wordPrefix (v : w.BfzVertex) {l : I ⊕ I}
    (hl : v.wordPrefix.getLast? = some l) : Sum.elim id id l = v.color := by
  have hsplit : v.wordPrefix.dropLast ++ [l] = v.wordPrefix :=
    dropLast_append_getLast? l (by simp [hl])
  have hp : v.wordPrefix.dropLast <+: w := (dropLast_prefix _).trans v.wordPrefix_isPrefix
  by_contra hc
  have hcount : v.wordPrefix.dropLast.bfzColorCount v.color = v.level := by
    calc
      _ = (v.wordPrefix.dropLast ++ [l]).bfzColorCount v.color := by simp [hc]
      _ = v.level := by rw [hsplit, bfzColorCount_wordPrefix]
  have h := ((v.wordPrefix_isPrefix_iff hp).mpr hcount.ge).length_le
  have hn : v.wordPrefix ≠ [] := by rintro he; simp [he] at hl
  rw [length_dropLast] at h
  have := length_pos_iff.mpr hn
  omega

@[simp]
theorem color_letter (v : w.BfzVertex) : Sum.elim id id v.letter = v.color := by
  cases h : v.wordPrefix.getLast? with
  | none => simp [letter, h]
  | some l => simpa [letter, h] using v.color_eq_of_getLast?_wordPrefix h

/-- A positive-level vertex with prefix length `a + 1` ends at letter `a` of the word. -/
theorem letter_of_wordPrefix_length_eq (v : w.BfzVertex) (hv : 0 < v.level)
    {a : Fin w.length} (hlen : v.wordPrefix.length = a.val + 1) :
    v.letter = w[a] := by
  rw [Fin.getElem_fin, v.letter_eq_getLast_wordPrefix (by simp [hv.ne']), getLast_eq_getElem]
  have ha : v.wordPrefix.length - 1 < v.wordPrefix.length := by omega
  simpa only [hlen, Nat.add_sub_cancel] using v.wordPrefix_isPrefix.getElem ha

/-- A positive-level vertex with prefix length `a + 1` has the colour of letter `a`. -/
theorem color_of_wordPrefix_length_eq (v : w.BfzVertex) (hv : 0 < v.level)
    {a : Fin w.length} (hlen : v.wordPrefix.length = a.val + 1) :
    v.color = Sum.elim id id w[a] := by
  rw [← v.color_letter, v.letter_of_wordPrefix_length_eq hv hlen]

/-- The prefix length strictly orders the levels of any fixed colour. -/
theorem wordPrefix_length_lt_iff_of_color_eq {u v : w.BfzVertex} (h : u.color = v.color) :
    u.wordPrefix.length < v.wordPrefix.length ↔ u.level < v.level := by
  suffices v.wordPrefix.length ≤ u.wordPrefix.length ↔ v.level ≤ u.level by
    simpa only [not_le] using not_congr this
  have hv := v.wordPrefix_isPrefix_iff u.wordPrefix_isPrefix
  rw [← h, u.bfzColorCount_wordPrefix] at hv
  refine ⟨fun hle ↦ hv.mp ?_, fun hle ↦ (hv.mpr hle).length_le⟩
  exact prefix_of_prefix_length_le v.wordPrefix_isPrefix u.wordPrefix_isPrefix hle

/-- A positive-level vertex is determined by the length of its prefix. -/
theorem eq_of_wordPrefix_length_eq {u v : w.BfzVertex} (hu : 0 < u.level)
    (h : u.wordPrefix.length = v.wordPrefix.length) : u = v := by
  have hp := prefix_of_prefix_length_le u.wordPrefix_isPrefix v.wordPrefix_isPrefix h.le
  have he := hp.eq_of_length h
  have hne : u.wordPrefix ≠ [] := fun hn ↦ hu.ne' ((u.wordPrefix_eq_nil_iff).mp hn)
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (fun hl ↦ hne (getLast?_eq_none_iff.mp hl))
  have hcolor := (u.color_eq_of_getLast?_wordPrefix hl).symm.trans
    (v.color_eq_of_getLast?_wordPrefix (he ▸ hl))
  apply BfzVertex.ext hcolor
  rw [← u.bfzColorCount_wordPrefix, ← v.bfzColorCount_wordPrefix, he, hcolor]

/-- Vertices of different colours have different prefix lengths when the second vertex has
positive level. -/
theorem wordPrefix_length_ne_of_color_ne {u v : w.BfzVertex} (hv : 0 < v.level)
    (h : u.color ≠ v.color) : u.wordPrefix.length ≠ v.wordPrefix.length :=
  fun heq ↦ h (congrArg BfzVertex.color (eq_of_wordPrefix_length_eq hv heq.symm).symm)

/-- A positive-level vertex is recovered by `ofPrefix` from its prefix and ending letter. -/
@[simp]
theorem ofPrefix_dropLast_wordPrefix (v : w.BfzVertex) (h : 0 < v.level) :
    ofPrefix v.wordPrefix.dropLast v.letter
      ((v.dropLast_wordPrefix_append_letter h).symm ▸ v.wordPrefix_isPrefix) = v := by
  apply eq_of_wordPrefix_length_eq (by simp)
  rw [wordPrefix_ofPrefix, v.dropLast_wordPrefix_append_letter h]

end BfzVertex
end List
