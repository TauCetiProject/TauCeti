/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive-recursive integer operations

For the standard `Denumerable`/`Primcodable` encoding of `ℤ` via `Equiv.intEquivNat`, the
splitting `Equiv.intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ` into nonnegative integers and `Int.negSucc` values
preserves codes, so it and its inverse are primitive recursive. From this we derive that integer
casts, `Int.negSucc`, negation, `Int.natAbs`, addition, subtraction, and multiplication are
primitive recursive.
-/

public section

open Encodable

namespace Primrec

/-- The splitting `Equiv.intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ` is primitive recursive. -/
theorem intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat := by
  refine encode_iff.1 (Primrec.encode.of_eq fun z => ?_)
  cases z <;> rfl

/-- The inverse of `Equiv.intEquivNatSumNat` is primitive recursive. -/
theorem intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm := by
  refine encode_iff.1 (Primrec.encode.of_eq fun s => ?_)
  cases s <;> rfl

/-- The cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) :=
  intEquivNatSumNat_symm.comp sumInl

/-- `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  intEquivNatSumNat_symm.comp sumInr

/-- Negation on `ℤ` is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  (sumCasesOn intEquivNatSumNat
    (ite (Primrec.eq.comp snd (const 0))
      (const (0 : ℤ))
      (int_negSucc.comp (nat_sub.comp snd (const 1)))).to₂
    (int_natCast.comp (succ.comp snd)).to₂).of_eq fun z => by
    cases z with
    | ofNat m => cases m <;> rfl
    | negSucc m => rfl

/-- `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs :=
  (sumCasesOn intEquivNatSumNat snd.to₂ (succ.comp snd).to₂).of_eq fun z => by
    cases z <;> rfl

end Primrec

namespace Primrec₂

open Primrec

private theorem int_add_of_nat_negSucc :
    Primrec₂ fun (m n : ℕ) => (m : ℤ) + Int.negSucc n :=
  (ite (nat_lt.comp snd fst)
    (int_natCast.comp (nat_sub.comp fst (succ.comp snd)))
    (int_negSucc.comp (nat_sub.comp snd fst))).to₂.of_eq fun m n => by
    split_ifs <;> omega

private theorem int_mul_of_nat_negSucc :
    Primrec₂ fun (m n : ℕ) => (m : ℤ) * Int.negSucc n :=
  (ite (Primrec.eq.comp fst (const 0))
    (const (0 : ℤ))
    (int_negSucc.comp (nat_sub.comp (nat_mul.comp fst (succ.comp snd)) (const 1)))).to₂.of_eq
    fun m n => by
      dsimp only
      split_ifs with h
      · simp [h]
      · have hpos : 1 ≤ m * n.succ := Nat.mul_pos (Nat.pos_of_ne_zero h) (Nat.succ_pos n)
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.mul_neg, ← Int.natCast_succ (m * n.succ - 1),
          Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, Int.natCast_mul, Int.natCast_succ]

/-- Addition on `ℤ` is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec₂ fun (m : ℕ) (w : ℤ) => (m : ℤ) + w :=
    (sumCasesOn (intEquivNatSumNat.comp snd)
      (int_natCast.comp (nat_add.comp (fst.comp fst) snd)).to₂
      (int_add_of_nat_negSucc.comp (fst.comp fst) snd).to₂).to₂.of_eq fun m w => by
      cases w <;> rfl
  have h2 : Primrec₂ fun (m : ℕ) (w : ℤ) => Int.negSucc m + w :=
    (sumCasesOn (intEquivNatSumNat.comp snd)
      (int_add_of_nat_negSucc.comp snd (fst.comp fst)).to₂
      (int_negSucc.comp (succ.comp (nat_add.comp (fst.comp fst) snd))).to₂).to₂.of_eq fun m w => by
      cases w with
      | ofNat n => exact add_comm _ _
      | negSucc n => dsimp [Equiv.intEquivNatSumNat]; omega
  exact (sumCasesOn (intEquivNatSumNat.comp fst)
    (h1.comp snd (snd.comp fst)).to₂
    (h2.comp snd (snd.comp fst)).to₂).to₂.of_eq fun z w => by
    cases z <;> rfl

/-- Subtraction on `ℤ` is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).to₂.of_eq fun z w => (sub_eq_add_neg z w).symm

/-- Multiplication on `ℤ` is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec₂ fun (m : ℕ) (w : ℤ) => (m : ℤ) * w :=
    (sumCasesOn (intEquivNatSumNat.comp snd)
      (int_natCast.comp (nat_mul.comp (fst.comp fst) snd)).to₂
      (int_mul_of_nat_negSucc.comp (fst.comp fst) snd).to₂).to₂.of_eq fun m w => by
      cases w <;> rfl
  have h2 : Primrec₂ fun (m : ℕ) (w : ℤ) => Int.negSucc m * w :=
    (sumCasesOn (intEquivNatSumNat.comp snd)
      (int_mul_of_nat_negSucc.comp snd (fst.comp fst)).to₂
      (int_natCast.comp (nat_mul.comp (succ.comp (fst.comp fst)) (succ.comp snd))).to₂).to₂.of_eq
      fun m w => by
      cases w with
      | ofNat n => exact mul_comm _ _
      | negSucc n => dsimp [Equiv.intEquivNatSumNat]; rw [Int.negSucc_mul_negSucc]; simp
  exact (sumCasesOn (intEquivNatSumNat.comp fst)
    (h1.comp snd (snd.comp fst)).to₂
    (h2.comp snd (snd.comp fst)).to₂).to₂.of_eq fun z w => by
    cases z <;> rfl

end Primrec₂
