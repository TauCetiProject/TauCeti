/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.BinaryNumeral

/-!
# Variable names for splitting long clauses

A low binary tag separates variables from the input formula and the auxiliary variables
introduced at a split. The latter use a unary suffix so a machine can write the current
auxiliary name directly from a tally stack.
-/

public section

namespace TauCeti.Propositional.ThreeCNF

open _root_.Computability

/-- Tag an original variable with a low one bit. -/
def originalNumber (v : ℕ) : ℕ := decodeNat (true :: encodeNat v)

/-- Tag the auxiliary variable for split `k` with a low zero bit and `k + 1` one bits. -/
def auxNumber (k : ℕ) : ℕ := decodeNat (false :: List.replicate (k + 1) true)

@[simp]
theorem encodeNat_originalNumber (v : ℕ) :
    encodeNat (originalNumber v) = true :: encodeNat v := by
  apply TauCeti.Computability.encodeNat_decodeNat_of_getLast?
  obtain h | h := TauCeti.Computability.mem_range_encodeNat_iff.mp ⟨v, rfl⟩
  · simp [h]
  · simp [List.getLast?_cons, h]

@[simp]
theorem encodeNat_auxNumber (k : ℕ) :
    encodeNat (auxNumber k) = false :: List.replicate (k + 1) true := by
  apply TauCeti.Computability.encodeNat_decodeNat_of_getLast?
  simp [List.getLast?_cons, List.getLast?_replicate]

theorem originalNumber_injective : Function.Injective originalNumber := by
  intro a b hab
  have hd : encodeNat a = encodeNat b := by simpa using congrArg encodeNat hab
  simpa only [decode_encodeNat] using congrArg decodeNat hd

theorem auxNumber_injective : Function.Injective auxNumber := by
  intro a b hab
  have hd := congrArg (fun v => (encodeNat v).length) hab
  simpa using hd

theorem originalNumber_ne_auxNumber (v k : ℕ) : originalNumber v ≠ auxNumber k := by
  intro h
  simpa using congrArg encodeNat h

end TauCeti.Propositional.ThreeCNF
