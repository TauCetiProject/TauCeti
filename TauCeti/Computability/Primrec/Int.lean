/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Primitive-recursive integer arithmetic

The integers are primitive-codable through `Denumerable ℤ`, whose encoding is that of `ℕ ⊕ ℕ`
transported along `Equiv.intEquivNatSumNat` (`Int.ofNat n ↦ inl n`, `Int.negSucc n ↦ inr n`). This
file shows that the integer ring operations are primitive recursive for this encoding.

Every function `F : α → ℤ` is the difference `f - g` of the two natural-valued functions
`f = (F ·).toNat` and `g = (-F ·).toNat`, and `F` is primitive recursive exactly when `f` and `g`
are (`Primrec.int_iff_exists_natCast_sub`). Addition, negation and multiplication act on such
differences by the familiar formulas, so they reduce to natural-number arithmetic.

## Main results

* `Primrec.int_natCast`, `Primrec.int_negSucc`, `Primrec.int_toNat`: the constructors of `ℤ` and
  the truncation to `ℕ` are primitive recursive.
* `Primrec.int_iff_exists_natCast_sub`: an integer-valued function is primitive recursive exactly
  when it is a difference of two primitive-recursive natural-valued functions.
* `Primrec.int_neg`, `Primrec.int_add`, `Primrec.int_sub`, `Primrec.int_mul`: the ring
  operations of `ℤ` are primitive recursive.
-/

public section

open Encodable

namespace Primrec

variable {α : Type*} [Primcodable α]

/-- The splitting `ℤ ≃ ℕ ⊕ ℕ` into nonnegative integers and negative successors is primitive
recursive: the encoding of `ℤ` is the encoding of `ℕ ⊕ ℕ` read along it. -/
theorem intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  encode_iff.1 <| Primrec.encode.of_eq fun z => by cases z <;> rfl

/-- The inverse of the splitting `ℤ ≃ ℕ ⊕ ℕ` is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  encode_iff.1 <| Primrec.encode.of_eq fun s => by cases s <;> rfl

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec (Nat.cast : ℕ → ℤ) :=
  intEquivNatSumNat_symm.comp sumInl

/-- `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  intEquivNatSumNat_symm.comp sumInr

/-- The truncation `Int.toNat : ℤ → ℕ` is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat :=
  (sumCasesOn intEquivNatSumNat snd.to₂ (const 0).to₂).of_eq fun z => by cases z <;> rfl

/-- The truncated negation `z ↦ (-z).toNat` is primitive recursive. -/
private theorem int_neg_toNat : Primrec fun z : ℤ => (-z).toNat :=
  (sumCasesOn intEquivNatSumNat (const 0).to₂ (succ.comp snd).to₂).of_eq fun z => by
    rcases z with (_ | _) | _ <;> rfl

/-- The difference `m - n` in `ℤ` of two natural numbers is primitive recursive in `m` and
`n`. -/
private theorem int_natCast_sub_natCast : Primrec₂ fun m n : ℕ => (m - n : ℤ) := by
  refine (ite (nat_le.comp snd fst) (int_natCast.comp (nat_sub.comp fst snd))
    (int_negSucc.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1)))).of_eq fun p => ?_
  split_ifs with h
  · simp [Nat.cast_sub h]
  · simp only [Int.negSucc_eq]
    omega

/-- An integer-valued function is primitive recursive exactly when it is the difference of two
primitive-recursive natural-valued functions. -/
theorem int_iff_exists_natCast_sub {F : α → ℤ} :
    Primrec F ↔ ∃ f g : α → ℕ, Primrec f ∧ Primrec g ∧ ∀ a, F a = f a - g a :=
  ⟨fun hF => ⟨_, _, int_toNat.comp hF, int_neg_toNat.comp hF,
      fun a => (Int.toNat_sub_toNat_neg (F a)).symm⟩,
    fun ⟨_, _, hf, hg, hF⟩ => (int_natCast_sub_natCast.comp hf hg).of_eq fun a => (hF a).symm⟩

/-- Negation of integers is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  int_iff_exists_natCast_sub.2 ⟨_, _, int_neg_toNat, int_toNat, fun z => by omega⟩

/-- Addition of integers is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  int_iff_exists_natCast_sub.2
    ⟨fun p => p.1.toNat + p.2.toNat, fun p => (-p.1).toNat + (-p.2).toNat,
      nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd),
      nat_add.comp (int_neg_toNat.comp fst) (int_neg_toNat.comp snd), fun p => by
        dsimp only
        omega⟩

/-- Subtraction of integers is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).of_eq fun p => (sub_eq_add_neg p.1 p.2).symm

/-- Multiplication of integers is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  refine int_iff_exists_natCast_sub.2
    ⟨fun p => p.1.toNat * p.2.toNat + (-p.1).toNat * (-p.2).toNat,
      fun p => p.1.toNat * (-p.2).toNat + (-p.1).toNat * p.2.toNat,
      nat_add.comp (nat_mul.comp (int_toNat.comp fst) (int_toNat.comp snd))
        (nat_mul.comp (int_neg_toNat.comp fst) (int_neg_toNat.comp snd)),
      nat_add.comp (nat_mul.comp (int_toNat.comp fst) (int_neg_toNat.comp snd))
        (nat_mul.comp (int_neg_toNat.comp fst) (int_toNat.comp snd)), fun p => ?_⟩
  have h₁ := Int.toNat_sub_toNat_neg p.1
  have h₂ := Int.toNat_sub_toNat_neg p.2
  push_cast
  linear_combination (-p.2) * h₁ - ((p.1.toNat : ℤ) - (-p.1).toNat) * h₂

end Primrec
