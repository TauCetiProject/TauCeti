/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.DeriveFintype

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
  rw [delim_eq_flatMap]
  simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-- Encode a pair of bit strings with a delimiter after the first string. -/
def pair (x w : List Bool) : List Bool := delim x ++ w

/-- The first field is delimited and the second field follows it verbatim. -/
theorem pair_eq (x w : List Bool) : pair x w = delim x ++ w := by rfl

@[simp]
theorem length_pair (x w : List Bool) : (pair x w).length = 2 * x.length + 1 + w.length := by
  simp [pair]

namespace PairDecoder

/-- The next input bit is a tag, a payload bit, or part of the second field. -/
inductive Phase
  | tag
  | bit
  | suffix
  deriving DecidableEq, Fintype

/-- Advance the finite control of the pair decoder. -/
@[expose]
def Phase.next : Phase → Bool → Phase
  | .tag, b => if b then .bit else .suffix
  | .bit, _ => .tag
  | .suffix, _ => .suffix

end PairDecoder

/-- The state of the pair decoder. The fields are accumulated in reverse order. -/
structure PairDecoder where
  /-- Which part of the pair the next bit belongs to. -/
  phase : PairDecoder.Phase
  /-- The bits already read from the first field. -/
  firstRev : List Bool
  /-- The bits already read from the second field. -/
  secondRev : List Bool

namespace PairDecoder

/-- The decoder starts at a tag with both fields empty. -/
@[expose]
def start : PairDecoder := ⟨.tag, [], []⟩

/-- Read one bit and update the fields and decoder phase. -/
@[expose]
def step (s : PairDecoder) (b : Bool) : PairDecoder :=
  let phase := s.phase.next b
  match s.phase with
  | .tag => { s with phase }
  | .bit => ⟨phase, b :: s.firstRev, s.secondRev⟩
  | .suffix => ⟨phase, s.firstRev, b :: s.secondRev⟩

/-- Read the input, retaining the final phase even if the closing tag is missing. -/
@[expose]
def read (bits : List Bool) : PairDecoder := bits.foldl step start

private theorem foldl_delim (x first second : List Bool) :
    (delim x).foldl step ⟨.tag, first, second⟩ = ⟨.suffix, x.reverse ++ first, second⟩ := by
  induction x generalizing first with
  | nil => simp [step, Phase.next]
  | cons b x ih => simp [step, Phase.next, ih, List.reverse_cons, List.append_assoc]

private theorem foldl_suffix (first second w : List Bool) :
    w.foldl step ⟨.suffix, first, second⟩ = ⟨.suffix, first, w.reverse ++ second⟩ := by
  induction w generalizing second with
  | nil => rfl
  | cons b w ih => simp [step, Phase.next, ih, List.reverse_cons, List.append_assoc]

private theorem read_spec (bits : List Bool) :
    let s := read bits
    let payload := s.firstRev.reverse.flatMap fun b => [true, b]
    match s.phase with
    | .tag => bits = payload ∧ s.secondRev = []
    | .bit => bits = payload ++ [true] ∧ s.secondRev = []
    | .suffix => bits = pair s.firstRev.reverse s.secondRev.reverse := by
  induction bits using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton bits b ih =>
    have hs : read (bits ++ [b]) = (read bits).step b := by simp [read]
    simp only [hs]
    generalize read bits = s at ih ⊢
    rcases s with ⟨phase, first, second⟩
    cases phase <;> cases b <;>
      simp_all [step, Phase.next, pair, delim_eq_flatMap, List.reverse_cons, List.flatMap_append,
        List.append_assoc]

end PairDecoder

/-- Read a pair, failing if the delimiter is missing. -/
def unpair (bits : List Bool) : Option (List Bool × List Bool) :=
  let s := PairDecoder.read bits
  if s.phase = .suffix then some (s.firstRev.reverse, s.secondRev.reverse) else none

/-- Both fields are available when the decoder has read the first field's closing tag. -/
theorem unpair_eq (bits : List Bool) :
    unpair bits = let s := PairDecoder.read bits
      if s.phase = .suffix then some (s.firstRev.reverse, s.secondRev.reverse) else none := (rfl)

@[simp]
theorem unpair_pair (x w : List Bool) : unpair (pair x w) = some (x, w) := by
  simp [unpair, pair, PairDecoder.read, PairDecoder.start, PairDecoder.foldl_delim,
    PairDecoder.foldl_suffix]

/-- A successful decode identifies the exact encoded pair. -/
theorem unpair_eq_some_iff {bits x w : List Bool} :
    unpair bits = some (x, w) ↔ bits = pair x w := by
  constructor
  · intro h
    have hs := PairDecoder.read_spec bits
    rw [unpair_eq] at h
    dsimp only at h hs
    split at h
    next hp =>
      rw [Option.some.injEq, Prod.mk.injEq] at h
      simpa only [hp, h.1, h.2] using hs
    next => contradiction
  · rintro rfl
    exact unpair_pair x w

/-- Both fields can be recovered uniquely from their paired string. -/
theorem injective2_pair : Function.Injective2 pair := by
  intro x y w v h
  simpa only [unpair_pair, Option.some.injEq, Prod.mk.injEq] using congrArg unpair h

end TauCeti.BitString
