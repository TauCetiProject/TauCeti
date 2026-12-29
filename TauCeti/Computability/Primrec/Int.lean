/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.Basic
import TauCeti.Computability.Primrec.Basic

/-!
# Primitive-recursive integer arithmetic

Mathlib's `Denumerable ℤ` instance encodes integers via `Equiv.intEquivNat`, which factors through
`Equiv.intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ` followed by `Equiv.natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ`. The
latter matches the standard encoding of `ℕ ⊕ ℕ` (`Sum.inl n ↦ 2 * n`, `Sum.inr n ↦ 2 * n + 1`),
so `Equiv.intEquivNatSumNat` and its inverse preserve codes and are therefore primitive recursive.
From this we obtain primitive-recursiveness of the cast `(↑) : ℕ → ℤ` and `Int.negSucc` and
of the ring operations negation, addition, subtraction and multiplication on `ℤ`.
-/

public section

namespace Primrec

/-- `Equiv.intEquivNatSumNat` is primitive recursive for the standard encodings of `ℤ` and
`ℕ ⊕ ℕ`. -/
theorem intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  encode_iff.1 <| Primrec.encode.of_eq fun z => by cases z <;> rfl

/-- `Equiv.intEquivNatSumNat.symm` is primitive recursive for the standard encodings of `ℕ ⊕ ℕ`
and `ℤ`. -/
theorem intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  encode_iff.1 <| Primrec.encode.of_eq fun s => by cases s <;> rfl

/-- The coercion `(↑) : ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) :=
  (intEquivNatSumNat_symm.comp sumInl).of_eq fun _ => rfl

/-- `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  (intEquivNatSumNat_symm.comp sumInr).of_eq fun _ => rfl

/-- Negation on `ℤ` is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have hpos : Primrec₂ fun (_ : ℤ) (m : ℕ) => -(m : ℤ) :=
    (nat_casesOn snd (const 0) (int_negSucc.comp snd).to₂).to₂.of_eq fun _ m => by
      cases m with
      | zero => simp
      | succ m => exact (Int.neg_ofNat_succ m).symm
  have hneg : Primrec₂ fun (_ : ℤ) (m : ℕ) => (m + 1 : ℤ) :=
    (int_natCast.comp (succ.comp snd)).to₂
  exact (sumCasesOn intEquivNatSumNat hpos hneg).of_eq fun z => by
    cases z with
    | ofNat m => simp [Equiv.intEquivNatSumNat, ← Int.ofNat_eq_natCast]
    | negSucc m => simp [Equiv.intEquivNatSumNat, Int.neg_negSucc]

/-- Subtracting two natural numbers in `ℤ` is primitive recursive. -/
theorem int_subNatNat : Primrec₂ Int.subNatNat :=
  (ite (nat_le.comp snd fst)
    (int_natCast.comp (nat_sub.comp fst snd))
    (int_negSucc.comp (pred.comp (nat_sub.comp snd fst)))).to₂.of_eq fun m n => by
    split_ifs with h
    · exact (Int.subNatNat_of_le h).symm
    · exact (Int.subNatNat_of_lt (Nat.lt_of_not_le h)).symm

/-- Addition on `ℤ` is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := Primrec₂.sumElim (int_natCast.comp nat_add).to₂
    (int_subNatNat.comp fst (succ.comp snd)).to₂
  have h2 := Primrec₂.sumElim (int_subNatNat.comp snd (succ.comp fst)).to₂
    (int_negSucc.comp (succ.comp nat_add)).to₂
  have h : Primrec₂ fun (a b : ℕ ⊕ ℕ) =>
      Equiv.intEquivNatSumNat.symm a + Equiv.intEquivNatSumNat.symm b :=
    (Primrec₂.sumElim h1.swap h2.swap).swap.of_eq fun a b => by
      cases a <;> cases b <;>
        simp [Function.swap, Equiv.intEquivNatSumNat,
          Int.ofNat_eq_natCast, Int.ofNat_add_negSucc, Int.negSucc_add_ofNat,
          Int.negSucc_add_negSucc]
  exact (h.comp (intEquivNatSumNat.comp fst) (intEquivNatSumNat.comp snd)).to₂.of_eq
    fun z w => by simp

/-- Subtraction on `ℤ` is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).to₂.of_eq fun z w => (sub_eq_add_neg z w).symm

/-- Multiplication on `ℤ` is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hpos := Primrec₂.sumElim (int_natCast.comp nat_mul).to₂
    (int_neg.comp (int_natCast.comp (nat_mul.comp fst (succ.comp snd)))).to₂
  have hneg := Primrec₂.sumElim
    (int_neg.comp (int_natCast.comp (nat_mul.comp (succ.comp fst) snd))).to₂
    (int_natCast.comp (nat_mul.comp (succ.comp fst) (succ.comp snd))).to₂
  have h : Primrec₂ fun (a b : ℕ ⊕ ℕ) =>
      Equiv.intEquivNatSumNat.symm a * Equiv.intEquivNatSumNat.symm b :=
    (Primrec₂.sumElim hpos.swap hneg.swap).swap.of_eq fun a b => by
      cases a <;> cases b <;> simp [Function.swap, Equiv.intEquivNatSumNat,
        Int.negSucc_eq, Int.ofNat_eq_natCast] <;> grind
  exact (h.comp (intEquivNatSumNat.comp fst) (intEquivNatSumNat.comp snd)).to₂.of_eq
    fun z w => by simp

end Primrec
