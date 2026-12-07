/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Self-delimiting encodings of bit strings

A list of encoded entries has a `true` tag before each entry and a final `false` tag.
The encoding of a list is self-delimiting whenever the entry encoding can be identified
in front of an arbitrary suffix. In particular, a pair of bit strings can use the encoded
first string followed by the second string verbatim.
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
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [encodeList_cons, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons, ih]
    omega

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

private theorem encodeList_append_of_decodeListAux {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ {bits a tail}, decode bits = some (a, tail) → encode a ++ tail = bits)
    (fuel : ℕ) {bits : List Bool} {as : List α} {tail : List Bool}
    (hdecode : decodeListAux decode fuel bits = some (as, tail)) :
    encodeList encode as ++ tail = bits := by
  induction fuel generalizing bits as tail with
  | zero => simp [decodeListAux] at hdecode
  | succ fuel ih =>
    rcases bits with _ | ⟨tag, bits⟩
    · simp [decodeListAux] at hdecode
    cases tag
    · simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq] at hdecode
      obtain ⟨rfl, rfl⟩ := hdecode
      simp
    · simp only [decodeListAux, Option.bind_eq_some_iff] at hdecode
      obtain ⟨⟨a, rest⟩, ha, htail⟩ := hdecode
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at htail
      obtain ⟨⟨bs, w⟩, hb, rfl, rfl⟩ := htail
      simp only [encodeList_cons, List.cons_append, List.append_assoc, ih hb, h ha]

/-- If each successful entry parse recovers the input prefix exactly, so does a list parse. -/
theorem encodeList_append_of_decodeList {α : Type*} {encode : α → List Bool}
    {decode : List Bool → Option (α × List Bool)}
    (h : ∀ {bits a tail}, decode bits = some (a, tail) → encode a ++ tail = bits)
    {bits : List Bool} {as : List α} {tail : List Bool}
    (hdecode : decodeList decode bits = some (as, tail)) :
    encodeList encode as ++ tail = bits :=
  encodeList_append_of_decodeListAux h _ hdecode

/-- The self-delimiting copy of a bit string, with each bit tagged by `true`. -/
def delim (x : List Bool) : List Bool := encodeList (fun b => [b]) x

@[simp]
theorem delim_nil : delim [] = [false] := by rfl

@[simp]
theorem delim_cons (b : Bool) (x : List Bool) : delim (b :: x) = true :: b :: delim x := by rfl

/-- The delimiter tags every bit and closes the field with a zero. -/
theorem delim_eq_flatMap (x : List Bool) :
    delim x = (x.flatMap fun b => [true, b]) ++ [false] :=
  encodeList_eq_flatMap (fun b => [b]) x

@[simp]
theorem length_delim (x : List Bool) : (delim x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [delim_cons, List.length_cons, ih]
    omega

/-- Encode a pair of bit strings with a delimiter after the first string. -/
def pair (x w : List Bool) : List Bool := delim x ++ w

/-- The first field is delimited and the second field follows it verbatim. -/
theorem pair_eq (x w : List Bool) : pair x w = delim x ++ w := by rfl

@[simp]
theorem length_pair (x w : List Bool) : (pair x w).length = 2 * x.length + 1 + w.length := by
  simp [pair]

private def readBit : List Bool → Option (Bool × List Bool)
  | [] => none
  | b :: bits => some (b, bits)

/-- Read a pair, failing if the delimiter is missing. -/
def unpair : List Bool → Option (List Bool × List Bool) := decodeList readBit

@[simp]
theorem unpair_pair (x w : List Bool) : unpair (pair x w) = some (x, w) := by
  exact decodeList_encodeList_append (fun _ _ => rfl) x w

/-- When parsing succeeds, the two fields reconstruct the entire input. -/
theorem pair_of_unpair {bits x w : List Bool} (h : unpair bits = some (x, w)) :
    pair x w = bits := by
  apply encodeList_append_of_decodeList _ h
  intro bits b tail hb
  cases bits with
  | nil => simp [readBit] at hb
  | cons a bits =>
    simp only [readBit, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rfl

/-- Both fields can be recovered uniquely from their paired string. -/
theorem injective2_pair : Function.Injective2 pair := by
  intro x y w v h
  simpa only [unpair_pair, Option.some.injEq, Prod.mk.injEq] using congrArg unpair h

end TauCeti.BitString
