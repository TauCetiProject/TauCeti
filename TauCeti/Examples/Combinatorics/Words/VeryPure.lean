/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.VeryPure

/-!
# A uniquely decodable language that is not very pure

Unique decoding does not imply very purity: over an alphabet with one letter `a`, the language
`{aa}` is uniquely decodable, but `a ++ a` can be cut in the middle.
-/

public section

open scoped Computability

namespace TauCeti.Examples.VeryPure

/-- The language `{aa}` over a one-letter alphabet. -/
def doubleLetter : Language Unit := {[(), ()]}

/-- The only word of `doubleLetter` is `aa`. -/
theorem mem_doubleLetter {b : List Unit} : b ∈ doubleLetter ↔ b = [(), ()] :=
  Iff.rfl

example : InformationTheory.IsUniquelyDecodable doubleLetter ∧ ¬doubleLetter.IsVeryPure := by
  have hflat {L : List (List Unit)} (hL : ∀ b ∈ L, b ∈ doubleLetter) :
      L = List.replicate L.length [(), ()] :=
    List.eq_replicate_length.2 fun b hb ↦ mem_doubleLetter.1 (hL b hb)
  have hlen {L : List (List Unit)} (hL : ∀ b ∈ L, b ∈ doubleLetter) :
      L.flatten.length = L.length * 2 := by
    rw [hflat hL]; simp
  refine ⟨fun L₁ L₂ h₁ h₂ h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg List.length h
    rw [hlen h₁, hlen h₂] at this
    rw [hflat h₁, hflat h₂, Nat.eq_of_mul_eq_mul_right (by decide) this]
  · have hmem : [()] ++ [()] ∈ doubleLetter∗ :=
      Language.join_mem_kstar (L := [[(), ()]]) (by simp [mem_doubleLetter])
    obtain ⟨L, hw, hL⟩ := (h.mem_kstar_of_append_mem hmem hmem).1
    have := hlen hL
    rw [← hw, List.length_singleton] at this
    omega

end TauCeti.Examples.VeryPure
