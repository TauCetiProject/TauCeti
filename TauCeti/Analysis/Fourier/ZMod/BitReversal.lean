/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mfweb
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Data.Nat.BitReverse
public import TauCeti.Data.ZMod.AddMulEquiv
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Bit reversal in the radix-two Fourier transform

The bit-reversal permutation takes the low `t` binary digits of a sample index in reverse order.
Splitting an index into two blocks swaps the high and low blocks and reverses each separately.
After reindexing rows and columns in opposite block orders, its permutation matrix is the
Kronecker product of the two smaller bit-reversal matrices.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, §5.2, Lemma 5.1.
-/

public section

open Matrix
open Nat (bitReverse bitReverse_lt bitReverse_bitReverse bitReverse_add)
open scoped Kronecker

namespace TauCeti

/-- Bit reversal as a permutation of the indices of a transform of length `2 ^ t`. -/
def bitReversalPerm (t : ℕ) : Equiv.Perm (ZMod (2 ^ t)) :=
  let f (j : ZMod (2 ^ t)) : ZMod (2 ^ t) := bitReverse t j.val
  have hf : Function.Involutive f := by
    intro j
    simp only [f, ZMod.val_natCast_of_lt (bitReverse_lt _ _), bitReverse_bitReverse,
      Nat.mod_eq_of_lt (ZMod.val_lt j), ZMod.natCast_zmod_val]
  hf.toPerm f

/-- The canonical representative of a permuted sample index. -/
@[simp] theorem val_bitReversalPerm (t : ℕ) (j : ZMod (2 ^ t)) :
    (bitReversalPerm t j).val = bitReverse t j.val :=
  ZMod.val_natCast_of_lt (bitReverse_lt _ _)

/-- Reversing the index reverses the order of its two blocks, as well as the bits within each
block. The input and output maps pack the low block first, in opposite coordinate orders. -/
theorem bitReversalPerm_permMatrix_submatrix (u v : ℕ) (R : Type*) [MulZeroOneClass R] :
    let pack := (zmodAddMulEquiv (2 ^ u) (2 ^ v)).trans
      (ZMod.ringEquivCongr (pow_add 2 u v).symm).toEquiv
    let swapPack := (Equiv.prodComm (ZMod (2 ^ u)) (ZMod (2 ^ v))).trans
      ((zmodAddMulEquiv (2 ^ v) (2 ^ u)).trans
        (ZMod.ringEquivCongr (by rw [pow_add, mul_comm] : 2 ^ v * 2 ^ u = 2 ^ (u + v))).toEquiv)
    ((bitReversalPerm (u + v)).permMatrix R).submatrix pack swapPack =
      (bitReversalPerm u).permMatrix R ⊗ₖ (bitReversalPerm v).permMatrix R := by
  intro pack swapPack
  have hpack (p : ZMod (2 ^ u) × ZMod (2 ^ v)) :
      bitReversalPerm (u + v) (pack p) =
        swapPack (bitReversalPerm u p.1, bitReversalPerm v p.2) := by
    apply ZMod.val_injective
    simp only [pack, swapPack, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.ringEquivCongr_val, val_zmodAddMulEquiv,
      val_bitReversalPerm]
    rw [add_comm u v, bitReverse_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt p.1.val_lt, zero_add]
    have hlo : bitReverse u (p.1.val + 2 ^ u * p.2.val) = bitReverse u p.1.val := by
      rw [← Nat.bitReverse_mod u (p.1.val + 2 ^ u * p.2.val), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt p.1.val_lt]
    rw [hlo]
    ac_rfl
  ext p ⟨a, b⟩
  rw [submatrix_apply, Matrix.kroneckerMap_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply,
    hpack, swapPack.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

end TauCeti
