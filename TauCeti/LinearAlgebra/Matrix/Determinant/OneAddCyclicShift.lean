/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The determinant of the identity plus the cyclic shift

The matrix `circulant (Pi.single 1 1)` indexed by `Fin m` is the permutation matrix of the cyclic
shift `j ↦ j + 1`. The integer matrix `1 + circulant (Pi.single 1 1)` has two entries `1` in every
column (one entry `2` when `m = 1`), so its determinant is even. When `m` is odd it is
nonsingular: a vector in its kernel changes sign at each step around the cycle, so it equals its
own negative after `m` steps and vanishes.

This is the incidence matrix of a cycle of length `m` with its vertices and edges listed in cyclic
order, and the two facts together show that the incidence matrix of an odd cycle is not totally
unimodular.

## Main results

* `Matrix.one_add_circulant_single_one_apply`: the entries of the identity plus the cyclic shift.
* `Matrix.even_det_one_add_circulant_single_one`: the determinant of the identity plus the cyclic
  shift is even.
* `Matrix.det_one_add_circulant_single_one_ne_zero`: in odd size, the identity plus the cyclic
  shift is nonsingular.
-/

public section

namespace Matrix

variable {m : ℕ} [NeZero m]

/-- The entries of the identity plus the cyclic shift: the entry in row `i` and column `j` counts
how many of `i = j` and `i = j + 1` hold. -/
theorem one_add_circulant_single_one_apply (i j : Fin m) :
    (1 + circulant (Pi.single 1 1) : Matrix (Fin m) (Fin m) ℤ) i j =
      (if i = j then 1 else 0) + if i = j + 1 then 1 else 0 := by
  simp only [Matrix.add_apply, Matrix.one_apply, circulant_apply, Pi.single_apply,
    sub_eq_iff_eq_add']

/-- **The identity plus the cyclic shift has even determinant**: every column has two entries
`1`, or a single entry `2` when `m = 1`. -/
theorem even_det_one_add_circulant_single_one :
    Even (1 + circulant (Pi.single 1 1) : Matrix (Fin m) (Fin m) ℤ).det := by
  rw [← ZMod.intCast_eq_zero_iff_even, ← eq_intCast (Int.castRingHom (ZMod 2)),
    RingHom.map_det]
  refine exists_vecMul_eq_zero_iff.1 ⟨1, one_ne_zero, funext fun j ↦ ?_⟩
  have hcol : ∑ i, (1 + circulant (Pi.single 1 1) : Matrix (Fin m) (Fin m) ℤ) i j = 2 := by
    simp only [one_add_circulant_single_one_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num
  simp only [vecMul, dotProduct, Pi.one_apply, one_mul, RingHom.mapMatrix_apply, map_apply,
    ← map_sum, hcol, Pi.zero_apply]
  decide

open Fin.NatCast in
/-- **In odd size, the identity plus the cyclic shift is nonsingular**: a vector in its kernel
changes sign at each step around the cycle, so it vanishes. -/
theorem det_one_add_circulant_single_one_ne_zero (hm : Odd m) :
    (1 + circulant (Pi.single 1 1) : Matrix (Fin m) (Fin m) ℤ).det ≠ 0 := by
  intro h₀
  obtain ⟨v, hv₀, hv⟩ := exists_mulVec_eq_zero_iff.2 h₀
  have step (j : Fin m) : v (j + 1) = -v j := by
    have := congrFun hv (j + 1)
    simp only [mulVec, dotProduct, one_add_circulant_single_one_apply, add_mul, ite_mul, one_mul,
      zero_mul, add_left_inj, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at this
    linarith
  have hpow (j : Fin m) (t : ℕ) : v (j + (t : Fin m)) = (-1) ^ t * v j := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.cast_succ, ← add_assoc, step, ih, pow_succ]; ring
  refine hv₀ (funext fun j ↦ ?_)
  have := hpow j m
  rw [Fin.natCast_self, add_zero, hm.neg_one_pow] at this
  simp only [Pi.zero_apply]
  linarith

end Matrix
