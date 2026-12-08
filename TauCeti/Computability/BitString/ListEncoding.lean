/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Self-delimiting lists of bit strings

A list code has a `true` tag before each encoded entry and a final `false` tag. An entry
decoder that returns the unread suffix lifts to a decoder for an entire list.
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

/-- Read a delimited list and return its unread suffix. The entry decoder itself reads one
entry and returns the remaining bits. -/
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

end TauCeti.BitString
