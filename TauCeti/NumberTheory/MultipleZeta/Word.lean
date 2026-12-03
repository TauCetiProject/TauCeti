/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.Basic

/-!
# Index words for multiple zeta values

A positive descending index `[k₁, …, k_r]` is encoded by the two-letter word
`0^(k₁-1)1 ⋯ 0^(k_r-1)1`, with `false` for zero and `true` for one.
This identifies positive indices with the empty word together with words ending in one.
Admissible indices correspond to the empty word together with words starting in zero and
ending in one. The word length is the index weight, and the number of ones is its depth.

The decoder counts the zeros preceding each one and discards trailing zeros. Its inverse
laws therefore have explicit domain restrictions: zero entries are excluded from indices,
and nonempty words must end in one. These restrictions are needed to transport the stuffle
product of indices to word coordinates and to label convergent iterated integrals.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
-/

public section

namespace TauCeti.MultipleZeta

/-- The word `0^(k₁-1)1 ⋯ 0^(k_r-1)1` associated with a descending index.
Zero entries have the same encoding as entries equal to one. -/
def encode : List ℕ → List Bool
  | [] => []
  | a :: k => List.replicate (a - 1) false ++ true :: encode k

@[simp] theorem encode_nil : encode [] = [] := (rfl)

/-- Encoding splits an index into its first zero block, its terminating one, and its tail. -/
theorem encode_cons (a : ℕ) (k : List ℕ) :
    encode (a :: k) = List.replicate (a - 1) false ++ true :: encode k := (rfl)

/-- The decoder with `c` pending zeros; trailing zeros produce no index entry. -/
def decodeAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | c, false :: w => decodeAux (c + 1) w
  | c, true :: w => (c + 1) :: decodeAux 0 w

/-- Decode a word by recording one plus the number of zeros before each one. -/
def decode (w : List Bool) : List ℕ := decodeAux 0 w

@[simp] theorem decodeAux_nil (c : ℕ) : decodeAux c [] = [] := (rfl)

@[simp] theorem decodeAux_false (c : ℕ) (w : List Bool) :
    decodeAux c (false :: w) = decodeAux (c + 1) w := (rfl)

@[simp] theorem decodeAux_true (c : ℕ) (w : List Bool) :
    decodeAux c (true :: w) = (c + 1) :: decode w := (rfl)

/-- Decoding starts with no pending zeros. -/
theorem decode_def (w : List Bool) : decode w = decodeAux 0 w := (rfl)

@[simp] theorem decode_false (w : List Bool) : decode (false :: w) = decodeAux 1 w := (rfl)

@[simp] theorem decode_nil : decode [] = [] := (rfl)

@[simp] theorem decode_true (w : List Bool) : decode (true :: w) = 1 :: decode w := (rfl)

/-- Decoding a complete block adds the pending zeros to its index entry. -/
theorem decodeAux_replicate_false (c n : ℕ) (w : List Bool) :
    decodeAux c (List.replicate n false ++ true :: w) = (c + n + 1) :: decode w := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (c + 1)

/-- Every entry produced by the decoder is positive, even for a word with trailing zeros. -/
@[simp] theorem positiveIndex_decodeAux (c : ℕ) (w : List Bool) :
    PositiveIndex (decodeAux c w) := by
  induction w generalizing c with
  | nil => simp
  | cons b w ih => cases b <;> simp [decode, ih]

/-- The decoder always produces a positive index. -/
@[simp] theorem positiveIndex_decode (w : List Bool) : PositiveIndex (decode w) :=
  positiveIndex_decodeAux 0 w

/-- Decoding recovers a positive index exactly. -/
@[simp] theorem decode_encode {k : List ℕ} (hk : PositiveIndex k) : decode (encode k) = k := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    obtain ⟨ha, hk⟩ := positiveIndex_cons.mp hk
    simp only [decode, encode_cons, decodeAux_replicate_false, zero_add]
    rw [Nat.sub_add_cancel ha]
    simpa only [decode] using congrArg (a :: ·) (ih hk)

/-- Encoding is injective on positive indices. -/
@[simp] theorem encode_inj {k l : List ℕ} (hk : PositiveIndex k) (hl : PositiveIndex l) :
    encode k = encode l ↔ k = l := by
  constructor
  · intro h
    simpa only [decode_encode hk, decode_encode hl] using congrArg decode h
  · exact congrArg encode

/-- An index word is empty or ends in one. -/
def IsIndexWord (w : List Bool) : Prop := w = [] ∨ w.getLast? = some true

/-- An admissible word is empty or starts in zero and ends in one. -/
def IsAdmissibleWord (w : List Bool) : Prop :=
  w = [] ∨ w.head? = some false ∧ w.getLast? = some true

/-- The endpoint criterion defining the carrier of index words. -/
theorem isIndexWord_iff (w : List Bool) :
    IsIndexWord w ↔ w = [] ∨ w.getLast? = some true := Iff.rfl

/-- The endpoint criterion defining the carrier of admissible words. -/
theorem isAdmissibleWord_iff (w : List Bool) :
    IsAdmissibleWord w ↔ w = [] ∨ w.head? = some false ∧ w.getLast? = some true := Iff.rfl

@[simp] theorem isIndexWord_nil : IsIndexWord [] := Or.inl rfl

@[simp] theorem isIndexWord_singleton (b : Bool) : IsIndexWord [b] ↔ b = true := by
  simp [IsIndexWord]

/-- Prepending a letter to a nonempty word does not change whether it ends in one. -/
theorem isIndexWord_cons {b : Bool} {w : List Bool} (hw : w ≠ []) :
    IsIndexWord (b :: w) ↔ IsIndexWord w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [IsIndexWord]

/-- Encoding produces an index word, including when the supplied index contains zero. -/
@[simp] theorem isIndexWord_encode (k : List ℕ) : IsIndexWord (encode k) := by
  induction k with
  | nil => exact isIndexWord_nil
  | cons a k ih =>
    rcases ih with h | h
    · simp [encode_cons, h, IsIndexWord]
    · simp [encode_cons, IsIndexWord, List.getLast?_append, List.getLast?_cons, h]

/-- Encoding a decoded nonempty index word restores its pending initial zeros as well. -/
theorem encode_decodeAux {w : List Bool} (hw : IsIndexWord w) (hne : w ≠ []) (c : ℕ) :
    encode (decodeAux c w) = List.replicate c false ++ w := by
  induction w generalizing c with
  | nil => contradiction
  | cons b w ih =>
    cases b with
    | false =>
      have hn : w ≠ [] := by rintro rfl; simp at hw
      have hw' := (isIndexWord_cons hn).mp hw
      rw [decodeAux_false, ih hw' hn (c + 1), List.replicate_succ', List.append_assoc]
      rfl
    | true =>
      cases w with
      | nil => simp [encode_cons]
      | cons b w =>
        have hw' := (isIndexWord_cons (by simp)).mp hw
        have hi := ih hw' (by simp) 0
        simpa [encode_cons, decode] using congrArg (fun v ↦ List.replicate c false ++ true :: v) hi

/-- Encoding recovers a word precisely on the carrier of index words. -/
@[simp] theorem encode_decode {w : List Bool} (hw : IsIndexWord w) : encode (decode w) = w := by
  by_cases hn : w = []
  · subst w; rfl
  · simpa [decode] using encode_decodeAux hw hn 0

/-- Positive indices and index words are equivalent via zero-block encoding. -/
def indexWordEquiv : {k : List ℕ // PositiveIndex k} ≃ {w : List Bool // IsIndexWord w} where
  toFun k := ⟨encode k, isIndexWord_encode k⟩
  invFun w := ⟨decode w, positiveIndex_decode w⟩
  left_inv k := Subtype.ext (decode_encode k.property)
  right_inv w := Subtype.ext (encode_decode w.property)

@[simp] theorem coe_indexWordEquiv (k : {k : List ℕ // PositiveIndex k}) :
    (indexWordEquiv k : List Bool) = encode k := (rfl)

@[simp] theorem coe_indexWordEquiv_symm (w : {w : List Bool // IsIndexWord w}) :
    (indexWordEquiv.symm w : List ℕ) = decode w := (rfl)

/-- Index words are exactly encodings of positive indices. -/
theorem isIndexWord_iff_exists_encode (w : List Bool) :
    IsIndexWord w ↔ ∃ k, PositiveIndex k ∧ encode k = w := by
  constructor
  · intro hw
    exact ⟨decode w, positiveIndex_decode w, encode_decode hw⟩
  · rintro ⟨k, _, rfl⟩
    exact isIndexWord_encode k

/-- Only the empty index encodes to the empty word. -/
@[simp] theorem encode_eq_nil_iff (k : List ℕ) : encode k = [] ↔ k = [] := by
  cases k <;> simp [encode_cons]

/-- Encoding respects concatenation of indices. -/
@[simp] theorem encode_append (k l : List ℕ) : encode (k ++ l) = encode k ++ encode l := by
  induction k with
  | nil => simp
  | cons a k ih => simp [encode_cons, ih, List.append_assoc]

/-- The length of an encoded positive index is its weight. -/
@[simp] theorem length_encode {k : List ℕ} (hk : PositiveIndex k) : (encode k).length = k.sum := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    obtain ⟨ha, hk⟩ := positiveIndex_cons.mp hk
    simp only [encode_cons, List.length_append, List.length_replicate, List.length_cons,
      ih hk, List.sum_cons]
    omega

/-- The number of ones in an index word is its index depth. -/
@[simp] theorem count_true_encode (k : List ℕ) : (encode k).count true = k.length := by
  induction k with
  | nil => rfl
  | cons a k ih => simp [encode_cons, List.count_replicate, ih]

/-- Decoding an index word recovers its weight from the word length. -/
@[simp] theorem sum_decode {w : List Bool} (hw : IsIndexWord w) :
    (decode w).sum = w.length := by
  rw [← length_encode (positiveIndex_decode w), encode_decode hw]

/-- The depth of the decoded index is the number of ones, for every word. -/
@[simp] theorem length_decodeAux (c : ℕ) (w : List Bool) :
    (decodeAux c w).length = w.count true := by
  induction w generalizing c with
  | nil => simp
  | cons b w ih => cases b <;> simp [decode_def, ih]

/-- The depth of the decoded index is the number of ones, even for trailing-zero words. -/
@[simp] theorem length_decode (w : List Bool) : (decode w).length = w.count true :=
  length_decodeAux 0 w

/-- The number of zeros in an encoded positive index is its weight minus its depth. -/
@[simp] theorem count_false_encode {k : List ℕ} (hk : PositiveIndex k) :
    (encode k).count false = k.sum - k.length := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    obtain ⟨ha, hk⟩ := positiveIndex_cons.mp hk
    have hl := length_encode hk
    have hc := count_true_encode k
    have hle : k.length ≤ k.sum := by
      rw [← hl, ← hc]
      exact List.count_le_length
    simp [encode_cons, ih hk]
    omega

@[simp] theorem isAdmissibleWord_nil : IsAdmissibleWord [] := Or.inl rfl

/-- An admissible word is in the index-word carrier. -/
theorem IsAdmissibleWord.isIndexWord {w : List Bool} (hw : IsAdmissibleWord w) : IsIndexWord w :=
  hw.imp id And.right

/-- A nonempty encoded index starts in zero exactly when its first entry is at least two. -/
theorem head?_encode_cons_eq_some_false_iff (a : ℕ) (k : List ℕ) :
    (encode (a :: k)).head? = some false ↔ 2 ≤ a := by
  cases a with
  | zero => simp [encode_cons]
  | succ a => cases a <;> simp [encode_cons, List.replicate_succ]

/-- Positivity and admissibility translate exactly into the two endpoint conditions on words. -/
@[simp] theorem isAdmissibleWord_encode_iff {k : List ℕ} (hk : PositiveIndex k) :
    IsAdmissibleWord (encode k) ↔ Admissible k := by
  cases k with
  | nil => simp
  | cons a k =>
    have he := isIndexWord_encode (a :: k)
    have hn : encode (a :: k) ≠ [] := by simp [encode_cons]
    simp only [IsIndexWord, hn, false_or] at he
    simp [IsAdmissibleWord, hn, he, head?_encode_cons_eq_some_false_iff,
      (positiveIndex_cons.mp hk).2]

/-- Admissibility of a decoded index is characterized by the word's endpoints. -/
@[simp] theorem admissible_decode_iff {w : List Bool} (hw : IsIndexWord w) :
    Admissible (decode w) ↔ IsAdmissibleWord w := by
  rw [← isAdmissibleWord_encode_iff (positiveIndex_decode w), encode_decode hw]

/-- The encoding equivalence restricts to admissible indices and admissible words. -/
def admissibleWordEquiv : {k : List ℕ // Admissible k} ≃
    {w : List Bool // IsAdmissibleWord w} where
  toFun k := ⟨encode k, (isAdmissibleWord_encode_iff k.property.positiveIndex).mpr k.property⟩
  invFun w := ⟨decode w, (admissible_decode_iff w.property.isIndexWord).mpr w.property⟩
  left_inv k := Subtype.ext (decode_encode k.property.positiveIndex)
  right_inv w := Subtype.ext (encode_decode w.property.isIndexWord)

@[simp] theorem coe_admissibleWordEquiv (k : {k : List ℕ // Admissible k}) :
    (admissibleWordEquiv k : List Bool) = encode k := (rfl)

@[simp] theorem coe_admissibleWordEquiv_symm (w : {w : List Bool // IsAdmissibleWord w}) :
    (admissibleWordEquiv.symm w : List ℕ) = decode w := (rfl)

/-- Admissible words are exactly encodings of admissible indices. -/
theorem isAdmissibleWord_iff_exists_encode (w : List Bool) :
    IsAdmissibleWord w ↔ ∃ k, Admissible k ∧ encode k = w := by
  constructor
  · intro hw
    exact ⟨decode w, (admissible_decode_iff hw.isIndexWord).mpr hw, encode_decode hw.isIndexWord⟩
  · rintro ⟨k, hk, rfl⟩
    exact (isAdmissibleWord_encode_iff hk.positiveIndex).mpr hk

end TauCeti.MultipleZeta
