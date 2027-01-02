/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.BitVec

/-!
# Binary words and their numerals

A word is a tuple `Fin n → Bool` with the least significant bit at index zero.
`TauCeti.BitWord.equivBitVec` identifies these tuples with Lean's bit vectors, preserving
both their unsigned values and their individual bits.
-/

public section

namespace TauCeti.BitWord

variable {n : ℕ}

/-- The unsigned binary numeral of a word, with the low bit first. -/
@[expose]
def num (b : Fin n → Bool) : ℕ := ∑ i, (b i).toNat * 2 ^ (i : ℕ)

/-- Pack a tuple of bits into a bit vector in increasing order of significance. -/
@[expose]
def equivBitVec : (Fin n → Bool) ≃ BitVec n :=
  (Equiv.piCongrRight fun _ ↦ finTwoEquiv.symm).trans
    (finFunctionFinEquiv.trans BitVec.equivFin.toEquiv.symm)

/-- Packing a word preserves its unsigned numeral. -/
@[simp] theorem toNat_equivBitVec (b : Fin n → Bool) : (equivBitVec b).toNat = num b := by
  rw [← BitVec.val_toFin, ← BitVec.equivFin_apply, ← RingEquiv.coe_toEquiv]
  simp only [equivBitVec, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, Equiv.apply_symm_apply,
    finFunctionFinEquiv_apply, Equiv.piCongrRight_apply, Pi.map_apply, num]
  exact Finset.sum_congr rfl fun i _ ↦ by cases b i <;> rfl

/-- Packing a word preserves the bit at each position. -/
@[simp] theorem getElem_equivBitVec (b : Fin n → Bool) (i : Fin n) :
    (equivBitVec b)[i.val] = b i := by
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  refine Eq.trans ?_ (congrFun (equivBitVec.symm_apply_apply b) i)
  generalize equivBitVec b = x
  simp only [equivBitVec, Equiv.symm_trans_apply, Equiv.symm_symm, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv, BitVec.equivFin_apply, Equiv.piCongrRight_symm_apply, Pi.map_apply]
  apply Bool.eq_iff_iff.mpr
  simp [finTwoEquiv, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]

end TauCeti.BitWord
