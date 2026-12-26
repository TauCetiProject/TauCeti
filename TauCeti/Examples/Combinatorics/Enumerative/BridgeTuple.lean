/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BridgeTuple
import Mathlib.Tactic.NormNum

/-!
# Examples of bridge tuples

There is one bridge tuple of length `0`, one of length `1`, three of length `2` and ten of
length `3`. The reverse of a bridge tuple, with the last entry `0` kept in place, need not be a
bridge tuple: `(-1, 1, 0)` is one, but `(1, -1, 0)` goes down by `2`.
-/

public section

namespace TauCeti.Examples.BridgeTuple

example : Nat.card {x : Fin 0 → ℤ // IsBridgeTuple x} = 1 := by
  simp

example : Nat.card {x : Fin 1 → ℤ // IsBridgeTuple x} = 1 := by
  simp [natCard_bridgeTuple]

example : Nat.card {x : Fin 2 → ℤ // IsBridgeTuple x} = 3 := by
  simp [natCard_bridgeTuple]

example : Nat.card {x : Fin 3 → ℤ // IsBridgeTuple x} = 10 := by
  norm_num [natCard_bridgeTuple, Nat.choose]

/-- The bridge tuple of length `1` is `(0)`. -/
example (a : ℤ) : IsBridgeTuple ![a] ↔ a = 0 := by
  simp [isBridgeTuple_succ_iff]
  omega

/-- The bridge tuples of length `2` are `(-1, 0)`, `(0, 0)` and `(1, 0)`. -/
example (a b : ℤ) : IsBridgeTuple ![a, b] ↔ (a = -1 ∨ a = 0 ∨ a = 1) ∧ b = 0 := by
  simp [isBridgeTuple_succ_iff]
  omega

example : IsBridgeTuple ![-1, 1, 0] := by
  simp [isBridgeTuple_succ_iff, Fin.forall_fin_two]

example : ¬ IsBridgeTuple ![1, -1, 0] := by
  simp [isBridgeTuple_succ_iff, Fin.forall_fin_two]

end TauCeti.Examples.BridgeTuple
