/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Ring

/-!
# Primitive-recursive integer arithmetic

This file records that the basic operations on `ℤ` — the constructors `Int.ofNat` and
`Int.negSucc`, case analysis, negation, addition, subtraction, multiplication, and `Int.natAbs` —
are primitive recursive with respect to the standard `Denumerable ℤ` encoding
(`Equiv.intEquivNat`).

## Main results

* `Primrec.int_natCast`, `Primrec.int_negSucc`: the constructors of `ℤ` are primitive recursive.
* `Primrec.int_casesOn`: case analysis on `ℤ` preserves primitive recursiveness.
* `Primrec.int_neg`, `Primrec.int_add`, `Primrec.int_sub`, `Primrec.int_mul`: ring arithmetic on
  `ℤ` is primitive recursive.
* `Primrec.int_natAbs`: absolute value `Int.natAbs` is primitive recursive.
-/

public section

namespace Primrec

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

private theorem encode_intEquivNatSumNat (z : ℤ) :
    Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
  cases z <;> rfl

private theorem primrec_intEquivNatSumNat : Primrec Equiv.intEquivNatSumNat :=
  encode_iff.1 <| Primrec.encode.of_eq fun z => (encode_intEquivNatSumNat z).symm

private theorem primrec_intEquivNatSumNat_symm : Primrec Equiv.intEquivNatSumNat.symm :=
  encode_iff.1 <| Primrec.encode.of_eq fun s => by
    rw [← encode_intEquivNatSumNat, Equiv.apply_symm_apply]

/-- The natural-number cast `ℕ → ℤ` is primitive recursive. -/
theorem int_natCast : Primrec ((↑) : ℕ → ℤ) :=
  primrec_intEquivNatSumNat_symm.comp sumInl

/-- The negative-successor constructor `Int.negSucc` is primitive recursive. -/
theorem int_negSucc : Primrec Int.negSucc :=
  primrec_intEquivNatSumNat_symm.comp sumInr

/-- Case analysis on `ℤ` preserves primitive recursiveness. -/
theorem int_casesOn {f : α → ℤ} {g h : α → ℕ → σ}
    (hf : Primrec f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => Int.casesOn (motive := fun _ => σ) (f a) (g a) (h a) :=
  (sumCasesOn (primrec_intEquivNatSumNat.comp hf) hg hh).of_eq fun a => by
    cases f a <;> rfl

/-- Integer negation is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  (int_casesOn .id
    (nat_casesOn snd (const (0 : ℤ)) (int_negSucc.comp snd).to₂).to₂
    (int_natCast.comp (succ.comp snd)).to₂).of_eq fun z => by
      cases z with
      | ofNat n => cases n <;> rfl
      | negSucc n => rfl

private theorem int_add_ofNat_negSucc :
    Primrec₂ fun m n : ℕ => (m : ℤ) + Int.negSucc n :=
  (ite (nat_lt.comp fst (succ.comp snd))
    (int_negSucc.comp (nat_sub.comp snd fst))
    (int_natCast.comp (nat_sub.comp fst (succ.comp snd)))).of_eq fun ⟨m, n⟩ => by
      dsimp; split_ifs <;> omega

/-- Integer addition is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  (int_casesOn fst
    (int_casesOn (snd.comp fst)
      (int_natCast.comp (nat_add.comp (snd.comp fst) snd)).to₂
      (int_add_ofNat_negSucc.comp (snd.comp fst) snd).to₂).to₂
    (int_casesOn (snd.comp fst)
      (int_add_ofNat_negSucc.comp snd (snd.comp fst)).to₂
      (int_negSucc.comp (succ.comp (nat_add.comp (snd.comp fst) snd))).to₂).to₂).of_eq
    fun ⟨x, y⟩ => by
      cases x <;> cases y <;> dsimp
      · exact rfl
      · exact rfl
      · exact add_comm _ _
      · omega

/-- Integer subtraction is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).of_eq fun ⟨x, y⟩ => (sub_eq_add_neg x y).symm

/-- Integer multiplication is primitive recursive. -/
theorem int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  (int_casesOn fst
    (int_casesOn (snd.comp fst)
      (int_natCast.comp (nat_mul.comp (snd.comp fst) snd)).to₂
      (int_neg.comp (int_natCast.comp (nat_mul.comp (snd.comp fst) (succ.comp snd)))).to₂).to₂
    (int_casesOn (snd.comp fst)
      (int_neg.comp (int_natCast.comp (nat_mul.comp (succ.comp (snd.comp fst)) snd))).to₂
      (int_natCast.comp (nat_mul.comp (succ.comp (snd.comp fst)) (succ.comp snd))).to₂).to₂).of_eq
    fun ⟨x, y⟩ => by
      cases x <;> cases y <;> simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.cast_mul,
        Nat.cast_succ] <;> ring

/-- Integer absolute value `Int.natAbs` is primitive recursive. -/
theorem int_natAbs : Primrec Int.natAbs :=
  (int_casesOn .id snd.to₂ (succ.comp snd).to₂).of_eq fun z => by
    cases z <;> rfl

end Primrec
