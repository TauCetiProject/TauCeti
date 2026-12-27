/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mfweb
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Data.Nat.Bit.Reverse
public import TauCeti.Data.ZMod.AddMulEquiv

/-!
# Bit reversal in the radix-two Fourier transform

The bit-reversal permutation takes the low `t` binary digits of a sample index in reverse order;
`TauCeti.permMatrix_bitReversalPerm_apply` gives the entries of its permutation matrix.
The packing maps `TauCeti.bitReversalPack` and `TauCeti.bitReversalSwapPack` put the first or
second block in the low bits. By `TauCeti.bitReversalPerm_pack`, reversing a packed index
swaps the blocks and reverses each separately.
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

/-- Bit reversal is its own inverse. -/
@[simp] theorem bitReversalPerm_symm (t : ℕ) :
    (bitReversalPerm t).symm = bitReversalPerm t := by
  -- The permutation uses the same function in both directions via `Involutive.toPerm`.
  rfl

/-- Reversing the bits of a sample index twice recovers that index. -/
@[simp] theorem bitReversalPerm_bitReversalPerm (t : ℕ) (j : ZMod (2 ^ t)) :
    bitReversalPerm t (bitReversalPerm t j) = j := by
  simpa only [bitReversalPerm_symm] using (bitReversalPerm t).symm_apply_apply j

/-- The entries of the bit-reversal permutation matrix: the entry at `(i, j)` is `1` if `j` is
the bit reversal of `i` and `0` otherwise, so that `(R a) i = a (rev_t i)`. -/
theorem permMatrix_bitReversalPerm_apply (t : ℕ) (R : Type*) [Zero R] [One R]
    (i j : ZMod (2 ^ t)) :
    (bitReversalPerm t).permMatrix R i j = if j.val = bitReverse t i.val then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, ← val_bitReversalPerm, (ZMod.val_injective _).eq_iff, eq_comm]

/-- Pack a pair of blocks with the `u`-bit first coordinate below the `v`-bit second one. -/
noncomputable def bitReversalPack (u v : ℕ) :
    ZMod (2 ^ u) × ZMod (2 ^ v) ≃ ZMod (2 ^ (u + v)) :=
  (zmodAddMulEquiv (2 ^ u) (2 ^ v)).trans (ZMod.ringEquivCongr (pow_add 2 u v).symm).toEquiv

/-- Pack a pair of blocks with the `v`-bit second coordinate below the `u`-bit first one. -/
noncomputable def bitReversalSwapPack (u v : ℕ) :
    ZMod (2 ^ u) × ZMod (2 ^ v) ≃ ZMod (2 ^ (u + v)) :=
  (Equiv.prodComm _ _).trans ((bitReversalPack v u).trans
    (ZMod.ringEquivCongr (by rw [add_comm v u])).toEquiv)

/-- The canonical representative of a packed index with the first coordinate low. -/
@[simp] theorem val_bitReversalPack (u v : ℕ) (p : ZMod (2 ^ u) × ZMod (2 ^ v)) :
    (bitReversalPack u v p).val = p.1.val + 2 ^ u * p.2.val := by
  rw [bitReversalPack, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    ZMod.ringEquivCongr_val, val_zmodAddMulEquiv]

/-- The canonical representative of a packed index with the second coordinate low. -/
@[simp] theorem val_bitReversalSwapPack (u v : ℕ) (p : ZMod (2 ^ u) × ZMod (2 ^ v)) :
    (bitReversalSwapPack u v p).val = p.2.val + 2 ^ v * p.1.val := by
  simp only [bitReversalSwapPack, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, ZMod.ringEquivCongr_val, val_bitReversalPack, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap]

/-- Reversing a packed sample index reverses each block and exchanges their positions. -/
theorem bitReversalPerm_pack (u v : ℕ) (p : ZMod (2 ^ u) × ZMod (2 ^ v)) :
    bitReversalPerm (u + v) (bitReversalPack u v p) =
      bitReversalSwapPack u v (bitReversalPerm u p.1, bitReversalPerm v p.2) := by
  apply ZMod.val_injective
  simp only [val_bitReversalPack, val_bitReversalSwapPack, val_bitReversalPerm]
  rw [add_comm u v, bitReverse_add, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt p.1.val_lt, zero_add]
  have hlo : bitReverse u (p.1.val + 2 ^ u * p.2.val) = bitReverse u p.1.val := by
    rw [← Nat.bitReverse_mod u (p.1.val + 2 ^ u * p.2.val), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt p.1.val_lt]
  rw [hlo]
  ac_rfl

/-- Indexing rows by `a + 2 ^ u * b` and columns by `b + 2 ^ v * a` gives the Kronecker product
of the width-`u` and width-`v` bit-reversal matrices from the width-`u + v` permutation matrix. -/
theorem bitReversalPerm_permMatrix_submatrix (u v : ℕ) (R : Type*) [MulZeroOneClass R] :
    ((bitReversalPerm (u + v)).permMatrix R).submatrix
        (bitReversalPack u v) (bitReversalSwapPack u v) =
      (bitReversalPerm u).permMatrix R ⊗ₖ (bitReversalPerm v).permMatrix R := by
  ext p ⟨a, b⟩
  rw [submatrix_apply, Matrix.kroneckerMap_apply]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply,
    bitReversalPerm_pack, (bitReversalSwapPack u v).injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

end TauCeti
