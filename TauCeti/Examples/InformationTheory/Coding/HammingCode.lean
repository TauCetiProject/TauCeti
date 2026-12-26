/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.ParityCheck.HammingCode

import Mathlib.Algebra.Field.ZMod

/-!
# Worked examples: small Hamming codes

The binary Hamming code of redundancy `3` is a `[7, 4, 3]` code, and the ternary Hamming code of
redundancy `2` is a `[4, 2, 3]` code. For redundancy `1` the code has one word of length `1`, so its
minimum distance is `0` by convention: the hypothesis `2 ≤ r` of
`TauCeti.hammingMinDist_hammingCode` is needed.
-/

public section

namespace TauCeti.HammingCodeExamples

/-- The binary Hamming code of redundancy `3` has length `7`. -/
theorem card_hammingPoint_two_three : Nat.card (HammingPoint (ZMod 2) 3) = 7 := by
  rw [card_hammingPoint]
  simp [Finset.sum_range_succ]

/-- The binary Hamming code of redundancy `3` has dimension `4`. -/
example : Module.finrank (ZMod 2) (hammingCode (ZMod 2) 3) = 4 := by
  have := finrank_hammingCode_add (ZMod 2) 3
  rw [card_hammingPoint_two_three] at this
  omega

/-- The binary Hamming code of redundancy `3` has minimum distance `3`. -/
example : Set.hammingMinDist
    (hammingCode (ZMod 2) 3 : Set (HammingPoint (ZMod 2) 3 → ZMod 2)) = 3 :=
  hammingMinDist_hammingCode (by norm_num)

/-- The ternary Hamming code of redundancy `2` has length `4`. -/
theorem card_hammingPoint_three_two : Nat.card (HammingPoint (ZMod 3) 2) = 4 := by
  rw [card_hammingPoint]
  simp [Finset.sum_range_succ]

/-- The ternary Hamming code of redundancy `2` has dimension `2`. -/
example : Module.finrank (ZMod 3) (hammingCode (ZMod 3) 2) = 2 := by
  have := finrank_hammingCode_add (ZMod 3) 2
  rw [card_hammingPoint_three_two] at this
  omega

/-- The ternary Hamming code of redundancy `2` has minimum distance `3`. -/
example : Set.hammingMinDist
    (hammingCode (ZMod 3) 2 : Set (HammingPoint (ZMod 3) 2 → ZMod 3)) = 3 :=
  hammingMinDist_hammingCode le_rfl

/-- The Hamming code of redundancy `1` has only one word, so its minimum distance is `0`. -/
example : Set.hammingMinDist
    (hammingCode (ZMod 2) 1 : Set (HammingPoint (ZMod 2) 1 → ZMod 2)) = 0 := by
  simp [hammingCode_eq_bot]

end TauCeti.HammingCodeExamples
