/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Lists of tagged bit strings

A list code has a `true` tag before each encoded entry and a final `false` tag. For the list
to be self-delimiting, the entry decoder must consume exactly one entry and return the untouched
suffix. Under this contract, a list followed by any suffix decodes to that list and suffix.
-/

public section

namespace TauCeti.BitString

/-- Encode a list using `true` before each entry code and `false` at the end. -/
def encodeList {α : Type*} (encode : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (encode a ++ encodeList encode as)

@[simp]
theorem encodeList_nil {α : Type*} (encode : α → List Bool) :
    encodeList encode [] = [false] := by rfl

@[simp]
theorem encodeList_cons {α : Type*} (encode : α → List Bool) (a : α) (as : List α) :
    encodeList encode (a :: as) = true :: (encode a ++ encodeList encode as) := by rfl

/-- The entry codes, preceded by their tags, followed by the closing tag. -/
theorem encodeList_eq_flatMap {α : Type*} (encode : α → List Bool) (as : List α) :
    encodeList encode as = (as.flatMap fun a => true :: encode a) ++ [false] := by
  induction as <;> simp [*, List.append_assoc]

/-- The list code has one tag per entry and a final tag. -/
theorem length_encodeList {α : Type*} (encode : α → List Bool) (as : List α) :
    (encodeList encode as).length = 1 + (as.map fun a => 1 + (encode a).length).sum := by
  simp [encodeList_eq_flatMap, List.length_flatMap, Nat.add_comm]

-- Every entry uses a tag bit, so the input length bounds the number of iterations.
private def decodeListAux {α : Type*} (decode : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | _ + 1, false :: tail => some ([], tail)
  | fuel + 1, true :: bits =>
    (decode bits).bind fun a =>
      (decodeListAux decode fuel a.2).map fun as => (a.1 :: as.1, as.2)
  | _, _ => none

/-- Read entries up to the first closing list tag and return the untouched suffix after it.
The round trip requires the supplied decoder to consume precisely one encoded entry and
return every bit that follows it. -/
def decodeList {α : Type*} (decode : List Bool → Option (α × List Bool)) (bits : List Bool) :
    Option (List α × List Bool) := decodeListAux decode bits.length bits

private theorem decodeListAux_encodeList_append {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ a tail, decode (encode a ++ tail) = some (a, tail))
    (as : List α) (tail : List Bool) (fuel : ℕ) (hfuel : as.length < fuel) :
    decodeListAux decode fuel (encodeList encode as ++ tail) = some (as, tail) := by
  induction as generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [decodeListAux]
  | cons a as ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hrest : as.length < fuel := by simpa using hfuel
      simp [decodeListAux, List.append_assoc, h, ih fuel hrest]

/-- A decoder for each entry gives a decoder for a list of entries. -/
theorem decodeList_encodeList_append {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ a tail, decode (encode a ++ tail) = some (a, tail))
    (as : List α) (tail : List Bool) :
    decodeList decode (encodeList encode as ++ tail) = some (as, tail) := by
  apply decodeListAux_encodeList_append h
  suffices as.length < (encodeList encode as).length by
    simp only [List.length_append]
    omega
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [encodeList_cons, List.length_cons, List.length_append]
    omega

/-- If each successful entry decode identifies the exact prefix it consumed, a successful list
decode identifies the whole list code and the untouched suffix. -/
theorem eq_encodeList_append_of_decodeList_eq_some {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ {bits a rest}, decode bits = some (a, rest) → bits = encode a ++ rest)
    {bits : List Bool} {as : List α} {tail : List Bool}
    (hs : decodeList decode bits = some (as, tail)) : bits = encodeList encode as ++ tail := by
  unfold decodeList at hs
  generalize bits.length = fuel at hs
  induction fuel generalizing bits as with
  | zero => simp [decodeListAux] at hs
  | succ fuel ih =>
    cases bits with
    | nil => simp [decodeListAux] at hs
    | cons b bits =>
      cases b with
      | false =>
        obtain ⟨rfl, rfl⟩ := Option.some.inj hs
        rfl
      | true =>
        simp only [decodeListAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
        obtain ⟨⟨a, rest⟩, hd, ⟨as', tail'⟩, ht, he⟩ := hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hrest : rest = encodeList encode as' ++ tail' := ih ht
        simp [h hd, hrest, List.append_assoc]

/-- List codes admit unique parsing even in front of arbitrary suffixes. A left
inverse for the entry encoding with arbitrary trailing bits suffices. -/
theorem encodeList_append_eq_iff {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ a tail, decode (encode a ++ tail) = some (a, tail))
    {as bs : List α} {u v : List Bool} :
    encodeList encode as ++ u = encodeList encode bs ++ v ↔ as = bs ∧ u = v := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hd := congrArg (decodeList decode) he
  rw [decodeList_encodeList_append h, decodeList_encodeList_append h] at hd
  exact Prod.mk.inj (Option.some.inj hd)

end TauCeti.BitString
