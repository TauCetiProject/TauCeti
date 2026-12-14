/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Encoding

/-!
# Canonical binary numerals

Mathlib's encoding of natural numbers is little-endian. Zero is encoded by the empty string
and every other numeral ends in a one.
-/

public section

open Computability

namespace TauCeti.Computability

/-- The most significant bit of a positive numeral is one. -/
@[simp]
theorem getLast?_encodePosNum (n : PosNum) : (encodePosNum n).getLast? = some true := by
  induction n <;> simp [encodePosNum, List.getLast?_cons, *]

/-- Decoding and re-encoding a bit string ending in one recovers the original numeral. -/
theorem encodePosNum_decodePosNum_of_getLast? {bits : List Bool}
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

/-- A natural number's binary encoding has exactly its bit size, including length zero for zero. -/
@[simp]
theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n.size := by
  conv_rhs => rw [← Num.to_of_nat n, ← Num.natSize_to_nat]
  unfold encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    simp only [encodeNum, Num.natSize]
    induction p <;> simp [encodePosNum, PosNum.natSize, *]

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
      simpa only [encodeNat, Num.of_to_nat, encodeNum] using encodePosNum_decodePosNum_of_getLast? h

/-- Decoding and re-encoding fixes exactly the canonical strings, including the empty
encoding of zero. -/
theorem encodeNat_decodeNat_iff {bits : List Bool} :
    encodeNat (decodeNat bits) = bits ↔ bits = [] ∨ bits.getLast? = some true := by
  rw [← mem_range_encodeNat_iff]
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rw [decode_encodeNat]

/-- A canonical numeral rounds back to its digits when the most significant bit is one. -/
theorem encodeNat_decodeNat_of_getLast? {bits : List Bool} (h : bits.getLast? = some true) :
    encodeNat (decodeNat bits) = bits :=
  encodeNat_decodeNat_iff.mpr (.inr h)

/-- Reading the most significant bit of a canonical numeral, with one as the default for zero. -/
@[simp]
theorem getD_getLast?_encodeNat (v : ℕ) : (encodeNat v).getLast?.getD true = true := by
  obtain h | h := mem_range_encodeNat_iff.mp ⟨v, rfl⟩ <;> simp [h]

/-- A reversed numeral is canonical when its first bit is one, with the empty list
representing zero. -/
theorem exists_encodeNat_eq_reverse (ds : List Bool) (h : ds.head?.getD true = true) :
    ∃ v, encodeNat v = ds.reverse := by
  apply mem_range_encodeNat_iff.mpr
  cases ds with
  | nil => exact Or.inl rfl
  | cons b ds =>
    have hb : b = true := h
    exact Or.inr (by simp [List.reverse_cons, hb])

end TauCeti.Computability
