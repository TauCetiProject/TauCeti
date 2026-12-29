/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive-recursive integer arithmetic

Mathlib gives `ℤ` its `Denumerable` (and hence `Primcodable`) instance via
`Equiv.intEquivNat`, which identifies `ℤ` with `ℕ ⊕ ℕ` through `Equiv.intEquivNatSumNat` and
then encodes `Sum.inl n` as `2 * n` and `Sum.inr n` as `2 * n + 1`. This matches the
encoding used by `Primcodable.sum` on `ℕ ⊕ ℕ`, so `Equiv.intEquivNatSumNat` and its inverse
are primitive recursive.

This file uses that case analysis to show that integer constructors, `Int.natAbs`, negation,
`Int.subNatNat`, addition, subtraction, multiplication, and natural-number powers are
primitive recursive.
-/

public section

namespace Primrec

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

private theorem encode_intEquivNatSumNat (z : ℤ) :
    Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
  cases z <;> rfl

/-- The canonical equivalence `ℤ ≃ ℕ ⊕ ℕ` is primitive recursive. -/
theorem intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  encode_iff.1 <| Primrec.encode.of_eq fun z => (encode_intEquivNatSumNat z).symm

/-- The inverse of `Equiv.intEquivNatSumNat` is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  encode_iff.1 <| Primrec.encode.of_eq fun s => by
    simpa using encode_intEquivNatSumNat (Equiv.intEquivNatSumNat.symm s)

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) :=
  (intEquivNatSumNat_symm.comp sumInl).of_eq fun _ => rfl

/-- `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  (intEquivNatSumNat_symm.comp sumInr).of_eq fun _ => rfl

/-- Case analysis on an integer is primitive recursive. -/
theorem int_casesOn {f : α → ℤ} {g h : α → ℕ → σ} (hf : Primrec f)
    (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => Int.casesOn (motive := fun _ => σ) (f a) (g a) (h a) :=
  (sumCasesOn (intEquivNatSumNat.comp hf) hg hh).of_eq fun a => by cases f a <;> rfl

/-- `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs :=
  (int_casesOn .id snd.to₂ (succ.comp snd).to₂).of_eq fun z => by cases z <;> rfl

/-- Integer negation is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  (int_casesOn .id
    (nat_casesOn snd (const 0) (int_negSucc.comp snd).to₂).to₂
    (int_natCast.comp (succ.comp snd)).to₂).of_eq fun z => by
      cases z with
      | ofNat n => cases n <;> rfl
      | negSucc n => rfl

/-- `Int.subNatNat` is primitive recursive. -/
theorem int_subNatNat : Primrec₂ Int.subNatNat :=
  (ite (nat_le.comp snd fst)
    (int_natCast.comp (nat_sub.comp fst snd))
    (int_negSucc.comp (pred.comp (nat_sub.comp snd fst)))).to₂.of_eq fun a b => by
      by_cases h : b ≤ a
      · simp [h, Int.subNatNat_eq_coe, Int.natCast_sub h]
      · simp only [h, ↓reduceIte, Int.subNatNat_eq_coe]
        have : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by omega
        rw [this]
        have : b - a = (b - a - 1) + 1 := by omega
        rw [this]
        rfl

/-- Integer addition is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  (int_casesOn fst
    (int_casesOn (snd.comp fst)
      (int_natCast.comp (nat_add.comp (snd.comp fst) snd)).to₂
      (int_subNatNat.comp (snd.comp fst) (succ.comp snd)).to₂).to₂
    (int_casesOn (snd.comp fst)
      (int_subNatNat.comp snd (succ.comp (snd.comp fst))).to₂
      (int_negSucc.comp (succ.comp (nat_add.comp (snd.comp fst) snd))).to₂).to₂).to₂.of_eq
    fun a b => by
      cases a <;> cases b <;> simp only [Int.ofNat_eq_natCast]
      · exact (Int.natCast_add _ _).symm
      · simp [Int.subNatNat_eq_coe]; omega
      · simp [Int.subNatNat_eq_coe]; omega
      · exact (Int.negSucc_add_negSucc _ _).symm

/-- Integer subtraction is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).to₂.of_eq fun a b => (sub_eq_add_neg a b).symm

/-- Integer multiplication is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  (int_casesOn fst
    (int_casesOn (snd.comp fst)
      (int_natCast.comp (nat_mul.comp (snd.comp fst) snd)).to₂
      (int_neg.comp (int_natCast.comp (nat_mul.comp (snd.comp fst) (succ.comp snd)))).to₂).to₂
    (int_casesOn (snd.comp fst)
      (int_neg.comp (int_natCast.comp (nat_mul.comp (succ.comp (snd.comp fst)) snd))).to₂
      (int_natCast.comp
        (nat_mul.comp (succ.comp (snd.comp fst)) (succ.comp snd))).to₂).to₂).to₂.of_eq
    fun a b => by
      cases a <;> cases b <;>
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natCast_mul, Int.mul_neg,
          Int.neg_mul, Int.neg_neg]
      all_goals simp [Int.natCast_add]

/-- Raising an integer to a natural-number power is primitive recursive. -/
theorem int_pow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) :=
  (nat_rec' snd (const 1)
    (int_mul.comp (snd.comp snd) (fst.comp fst)).to₂).to₂.of_eq fun a n => by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, ih]

end Primrec
