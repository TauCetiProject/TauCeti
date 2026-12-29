/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Computability.Primrec.Basic

/-!
# Primitive-recursive integer arithmetic

Mathlib's `Denumerable ℤ` instance encodes integers via `Equiv.intEquivNat`, which factors through
`Equiv.intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ` followed by `Equiv.natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ`. The
latter matches the standard encoding of `ℕ ⊕ ℕ` (`Sum.inl n ↦ 2 * n`, `Sum.inr n ↦ 2 * n + 1`),
so `Equiv.intEquivNatSumNat` and its inverse preserve codes and are therefore primitive recursive.
From this we obtain primitive-recursiveness of the constructors `Int.ofNat` and `Int.negSucc` and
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

/-- `Int.ofNat` is primitive recursive. -/
theorem int_ofNat : Primrec Int.ofNat :=
  (intEquivNatSumNat_symm.comp sumInl).of_eq fun _ => rfl

/-- `Nat.cast : ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec (Nat.cast : ℕ → ℤ) :=
  int_ofNat

/-- `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  (intEquivNatSumNat_symm.comp sumInr).of_eq fun _ => rfl

/-- Negation on `ℤ` is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have hpos : Primrec₂ fun (_ : ℤ) (m : ℕ) => (m : ℤ).neg :=
    (nat_casesOn snd (const 0) (int_negSucc.comp snd).to₂).to₂.of_eq fun _ m => by
      cases m <;> rfl
  have hneg : Primrec₂ fun (_ : ℤ) (m : ℕ) => (m + 1 : ℤ) :=
    (int_ofNat.comp (succ.comp snd)).to₂
  exact (sumCasesOn intEquivNatSumNat hpos hneg).of_eq fun z => by
    cases z with
    | ofNat m => cases m <;> rfl
    | negSucc m => rfl

/-- Subtracting two natural numbers in `ℤ` is primitive recursive. -/
private theorem int_subNatNat : Primrec₂ Int.subNatNat :=
  (ite (nat_le.comp snd fst)
    (int_ofNat.comp (nat_sub.comp fst snd))
    (int_negSucc.comp (pred.comp (nat_sub.comp snd fst)))).to₂.of_eq fun m n => by
    unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hle : n ≤ m := by omega
      simp [hle]
    | succ k =>
      have hlt : ¬ n ≤ m := by omega
      simp [hlt]

/-- Addition on `ℤ` is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 : Primrec₂ fun (m : ℕ) (n : ℕ ⊕ ℕ) =>
      Sum.elim (fun k => Int.ofNat (m + k)) (fun k => Int.subNatNat m (k + 1)) n :=
    sumCasesOn snd
      (int_ofNat.comp (nat_add.comp (fst.comp fst) snd)).to₂
      (int_subNatNat.comp (fst.comp fst) (succ.comp snd)).to₂
  have h2 : Primrec₂ fun (m : ℕ) (n : ℕ ⊕ ℕ) =>
      Sum.elim (fun k => Int.subNatNat k (m + 1)) (fun k => Int.negSucc (m + k + 1)) n :=
    sumCasesOn snd
      (int_subNatNat.comp snd (succ.comp (fst.comp fst))).to₂
      (int_negSucc.comp (succ.comp (nat_add.comp (fst.comp fst) snd))).to₂
  have h : Primrec₂ fun (a b : ℕ ⊕ ℕ) =>
      Equiv.intEquivNatSumNat.symm a + Equiv.intEquivNatSumNat.symm b :=
    (sumCasesOn fst
      (h1.comp snd (snd.comp fst)).to₂
      (h2.comp snd (snd.comp fst)).to₂).to₂.of_eq fun a b => by
      cases a <;> cases b <;> rfl
  exact (h.comp (intEquivNatSumNat.comp fst) (intEquivNatSumNat.comp snd)).to₂.of_eq
    fun z w => by simp

/-- Subtraction on `ℤ` is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).to₂.of_eq fun z w => (sub_eq_add_neg z w).symm

/-- Multiplication on `ℤ` is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hpos : Primrec₂ fun (m : ℕ) (n : ℕ ⊕ ℕ) =>
      Sum.elim (fun k => Int.ofNat (m * k)) (fun k => -(Int.ofNat (m * (k + 1)))) n :=
    sumCasesOn snd
      (int_ofNat.comp (nat_mul.comp (fst.comp fst) snd)).to₂
      (int_neg.comp (int_ofNat.comp (nat_mul.comp (fst.comp fst) (succ.comp snd)))).to₂
  have hneg : Primrec₂ fun (m : ℕ) (n : ℕ ⊕ ℕ) =>
      Sum.elim (fun k => -(Int.ofNat ((m + 1) * k))) (fun k => Int.ofNat ((m + 1) * (k + 1))) n :=
    sumCasesOn snd
      (int_neg.comp (int_ofNat.comp (nat_mul.comp (succ.comp (fst.comp fst)) snd))).to₂
      (int_ofNat.comp (nat_mul.comp (succ.comp (fst.comp fst)) (succ.comp snd))).to₂
  have h : Primrec₂ fun (a b : ℕ ⊕ ℕ) =>
      Equiv.intEquivNatSumNat.symm a * Equiv.intEquivNatSumNat.symm b :=
    (sumCasesOn fst
      (hpos.comp snd (snd.comp fst)).to₂
      (hneg.comp snd (snd.comp fst)).to₂).to₂.of_eq fun a b => by
      cases a <;> cases b <;> simp [Equiv.intEquivNatSumNat,
        Int.negSucc_eq, Int.ofNat_eq_natCast] <;> grind
  exact (h.comp (intEquivNatSumNat.comp fst) (intEquivNatSumNat.comp snd)).to₂.of_eq
    fun z w => by simp

end Primrec
