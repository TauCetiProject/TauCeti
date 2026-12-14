/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Notation.Indicator
import TauCeti.InformationTheory.Hamming

/-!
# Splitting a word into two words of smaller Hamming weight

A word of Hamming weight at most `t₁ + t₂` is the sum of a word of weight at most `t₁` and a word
of weight at most `t₂`: restrict the word to a part of its support with at most `t₁` coordinates,
and to the rest of its support.

## Main statements

* `TauCeti.exists_add_eq_and_hammingNorm_le_of_hammingNorm_le_add`: the split of a word of weight
  at most `t₁ + t₂`.
-/

public section

namespace TauCeti

variable {ι A : Type*} [Fintype ι] [AddZeroClass A] [DecidableEq A]

/-- A word of Hamming weight at most `t₁ + t₂` is the sum of a word of weight at most `t₁` and a
word of weight at most `t₂`. -/
theorem exists_add_eq_and_hammingNorm_le_of_hammingNorm_le_add {x : ι → A} {t₁ t₂ : ℕ}
    (h : hammingNorm x ≤ t₁ + t₂) :
    ∃ y z : ι → A, y + z = x ∧ hammingNorm y ≤ t₁ ∧ hammingNorm z ≤ t₂ := by
  classical
  -- `S` is the support of `x`, and `B ⊆ S` keeps `hammingNorm x - t₂ ≤ t₁` of its coordinates.
  let S : Finset ι := {i | x i ≠ 0}
  have hS : S.card = hammingNorm x := by rw [hammingNorm]
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := hammingNorm x - t₂) (by omega)
  refine ⟨(B : Set ι).indicator x, ((S \ B : Finset ι) : Set ι).indicator x, ?_,
    (hammingNorm_indicator_le B x).trans (by omega), (hammingNorm_indicator_le _ x).trans ?_⟩
  · ext i
    by_cases hi : i ∈ B
    · simp [hi]
    · by_cases hx : x i = 0 <;> simp [hi, hx, S]
  · rw [Finset.card_sdiff_of_subset hBS]
    omega

end TauCeti
