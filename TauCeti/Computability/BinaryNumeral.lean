/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Encoding
import Mathlib.Data.Num.Lemmas

/-!
# Canonical binary numerals

Mathlib's encoding of natural numbers is little-endian. Zero is encoded by the empty string
and every other numeral ends in a one.
-/

public section

namespace Computability

private theorem getLast?_encodePosNum (n : PosNum) : (encodePosNum n).getLast? = some true := by
  induction n <;> simp [encodePosNum, List.getLast?_cons, *]

private theorem encode_decodePosNum_of_getLast? {bits : List Bool}
    (h : bits.getLast? = some true) : encodePosNum (decodePosNum bits) = bits := by
  induction bits with
  | nil => simp at h
  | cons b bits ih =>
    cases bits with
    | nil =>
      have hb : b = true := by simpa using h
      subst b
      rfl
    | cons a bits =>
      have htail := ih (by simpa only [List.getLast?_cons_cons] using h)
      cases b <;> simp [decodePosNum, encodePosNum, htail]

/-- The natural-number codes are exactly the empty string and the strings ending in one. -/
theorem mem_range_encodeNat_iff {bits : List Bool} :
    bits ∈ Set.range encodeNat ↔ bits = [] ∨ bits.getLast? = some true := by
  constructor
  · rintro ⟨n, rfl⟩
    unfold encodeNat
    cases (n : Num)
    · exact Or.inl rfl
    · exact Or.inr (getLast?_encodePosNum _)
  · rintro (rfl | h)
    · exact ⟨0, rfl⟩
    · refine ⟨(Num.pos (decodePosNum bits) : ℕ), ?_⟩
      simpa only [encodeNat, Num.of_to_nat, encodeNum] using encode_decodePosNum_of_getLast? h

/-- A reversed numeral is canonical when its first bit is one, with the empty list
representing zero. -/
theorem exists_encodeNat_eq_reverse (ds : List Bool) (h : ds.head?.getD true = true) :
    ∃ v, Computability.encodeNat v = ds.reverse := by
  apply mem_range_encodeNat_iff.mpr
  cases ds with
  | nil => exact Or.inl rfl
  | cons b ds =>
    have hb : b = true := h
    exact Or.inr (by simp [List.reverse_cons, hb])

end Computability
