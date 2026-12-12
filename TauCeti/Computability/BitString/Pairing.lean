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
import TauCeti.Computability.BitString.ListEncoding

/-!
# Self-delimiting encodings of bit strings

A pair consists of a self-delimiting first field followed by a second field verbatim.
The pure decoder reads both fields from left to right. Its finite control and two reversed
accumulators describe the state of a scan after each input bit.
-/

public section

namespace TauCeti.BitString

/-- The self-delimiting copy of a bit string, with each bit tagged by `true`. -/
def delim (x : List Bool) : List Bool := encodeList (fun b => [b]) x

@[simp]
theorem delim_nil : delim [] = [false] := by simp [delim]

@[simp]
theorem delim_cons (b : Bool) (x : List Bool) : delim (b :: x) = true :: b :: delim x := by
  simp [delim]

/-- The delimiter tags every bit and closes the field with a zero. -/
theorem delim_eq_flatMap (x : List Bool) :
    delim x = (x.flatMap fun b => [true, b]) ++ [false] :=
  encodeList_eq_flatMap (fun b => [b]) x

/-- Delimiting a unary string writes two one bits per digit and a closing zero. -/
theorem delim_replicate_true (n : ℕ) :
    delim (List.replicate n true) = List.replicate (n + n) true ++ [false] := by
  have pair : [true, true] = List.replicate 2 true := rfl
  simp only [delim_eq_flatMap, List.flatMap_replicate, pair, List.flatten_replicate_replicate,
    Nat.mul_two]

@[simp]
theorem length_delim (x : List Bool) : (delim x).length = 2 * x.length + 1 := by
  rw [delim_eq_flatMap]
  simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-- Encode a pair of bit strings with a delimiter after the first string. -/
def pair (x w : List Bool) : List Bool := delim x ++ w

/-- The first field is delimited and the second field follows it verbatim. -/
theorem pair_def (x w : List Bool) : pair x w = delim x ++ w := by rfl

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
def Phase.next : Phase → Bool → Phase
  | .tag, b => if b then .bit else .suffix
  | .bit, _ => .tag
  | .suffix, _ => .suffix

@[simp]
theorem Phase.next_tag (b : Bool) : Phase.tag.next b = (if b then .bit else .suffix) := (rfl)

@[simp]
theorem Phase.next_bit (b : Bool) : Phase.bit.next b = .tag := (rfl)

@[simp]
theorem Phase.next_suffix (b : Bool) : Phase.suffix.next b = .suffix := (rfl)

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

/-- Read one bit and update the fields and decoder phase. -/
def step (s : PairDecoder) (b : Bool) : PairDecoder :=
  let phase := s.phase.next b
  match s.phase with
  | .tag => { s with phase }
  | .bit => ⟨phase, b :: s.firstRev, s.secondRev⟩
  | .suffix => ⟨phase, s.firstRev, b :: s.secondRev⟩

@[simp]
theorem step_tag (first second : List Bool) (b : Bool) :
    step ⟨.tag, first, second⟩ b = ⟨Phase.tag.next b, first, second⟩ := (rfl)

@[simp]
theorem step_bit (first second : List Bool) (b : Bool) :
    step ⟨.bit, first, second⟩ b = ⟨.tag, b :: first, second⟩ := (rfl)

@[simp]
theorem step_suffix (first second : List Bool) (b : Bool) :
    step ⟨.suffix, first, second⟩ b = ⟨.suffix, first, b :: second⟩ := (rfl)

/-- Read the input, retaining the final phase even if the closing tag is missing. -/
def read (bits : List Bool) : PairDecoder := bits.foldl step ⟨.tag, [], []⟩

@[simp]
theorem read_nil : read [] = ⟨.tag, [], []⟩ := (rfl)

/-- Continuing a scan reads the concatenation of the two inputs. -/
theorem foldl_step_read (xs ys : List Bool) : ys.foldl step (read xs) = read (xs ++ ys) := by
  simp [read]

@[simp]
theorem read_append_singleton (bits : List Bool) (b : Bool) :
    read (bits ++ [b]) = (read bits).step b := by
  rw [← foldl_step_read, List.foldl_cons, List.foldl_nil]

/-- The two fields together contain at most as many bits as the input prefix read so far. -/
theorem length_fields_le (bits : List Bool) :
    (read bits).firstRev.length + (read bits).secondRev.length ≤ bits.length := by
  induction bits using List.reverseRecOn with
  | nil => simp
  | append_singleton bits b ih =>
    simp only [read_append_singleton, List.length_append, List.length_singleton]
    generalize read bits = s at ih ⊢
    obtain ⟨phase, first, second⟩ := s
    cases phase <;> simp_all <;> omega

/-- Reading a whole delimited field places its reversed bits in the first accumulator. -/
theorem foldl_delim (x first second : List Bool) :
    (delim x).foldl step ⟨.tag, first, second⟩ = ⟨.suffix, x.reverse ++ first, second⟩ := by
  induction x generalizing first with
  | nil => simp
  | cons b x ih => simp [ih, List.reverse_cons, List.append_assoc]

/-- Once the closing tag is read, subsequent bits enter the second accumulator. -/
theorem foldl_suffix (first second w : List Bool) :
    w.foldl step ⟨.suffix, first, second⟩ = ⟨.suffix, first, w.reverse ++ second⟩ := by
  induction w generalizing second with
  | nil => rfl
  | cons b w ih => simp [ih, List.reverse_cons, List.append_assoc]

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
    simp only [read_append_singleton]
    generalize read bits = s at ih ⊢
    rcases s with ⟨phase, first, second⟩
    cases phase <;> cases b <;>
      simp_all [pair, delim_eq_flatMap, List.reverse_cons, List.flatMap_append,
        List.append_assoc]

end PairDecoder

/-- Read a pair, failing if the delimiter is missing. -/
def unpair (bits : List Bool) : Option (List Bool × List Bool) :=
  let s := PairDecoder.read bits
  if s.phase = .suffix then some (s.firstRev.reverse, s.secondRev.reverse) else none

/-- A scan that reached the closing tag has recovered both fields. -/
theorem unpair_of_phase_eq_suffix {bits : List Bool} (h : (PairDecoder.read bits).phase = .suffix) :
    unpair bits = some ((PairDecoder.read bits).firstRev.reverse,
      (PairDecoder.read bits).secondRev.reverse) := by simp [unpair, h]

/-- A scan that ends before the closing tag rejects the input. -/
theorem unpair_of_phase_ne_suffix {bits : List Bool} (h : (PairDecoder.read bits).phase ≠ .suffix) :
    unpair bits = none := by simp [unpair, h]

@[simp]
theorem unpair_pair (x w : List Bool) : unpair (pair x w) = some (x, w) := by
  simp [unpair, pair, PairDecoder.read, PairDecoder.foldl_delim, PairDecoder.foldl_suffix]

/-- A successful decode identifies the exact encoded pair. -/
theorem unpair_eq_some_iff {bits x w : List Bool} :
    unpair bits = some (x, w) ↔ bits = pair x w := by
  constructor
  · intro h
    have hs := PairDecoder.read_spec bits
    rw [unpair] at h
    dsimp only at h hs
    split at h
    next hp =>
      rw [Option.some.injEq, Prod.mk.injEq] at h
      simpa only [hp, h.1, h.2] using hs
    next => contradiction
  · rintro rfl
    exact unpair_pair x w

/-- Both fields can be recovered uniquely from their paired string. -/
theorem pair_injective2 : Function.Injective2 pair := by
  intro x y w v h
  simpa only [unpair_pair, Option.some.injEq, Prod.mk.injEq] using congrArg unpair h

end TauCeti.BitString
