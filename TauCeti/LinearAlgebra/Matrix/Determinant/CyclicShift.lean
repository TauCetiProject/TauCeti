/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.BigOperators.ZPow
public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant of a cyclic difference operator

Translation of the indices contributes the sign of a permutation. The exponents of
the local parameter sum to the step, even when the translation has several orbits.
For the iterate formula see `TauCeti.Algebra.Group.Action.CyclicShift`.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac.
  Sci. Toulouse **16** (2007), §1.4, Proposition 1.3 and its proof.
-/

public section

variable {m : ℕ} [NeZero m]

/-- The determinant of a weighted shift for an arbitrary integral step, with the
sign of the translation permutation. -/
theorem Matrix.det_submatrix_diagonal_addRight {R : Type*} [CommRing R] (a : ℤ)
    (z : Rˣ) (c : ZMod m → R) :
    ((Matrix.diagonal (fun i : ZMod m ↦ c i * ↑(z ^ ((a + i.val) / m)))).submatrix
      (Equiv.addRight (a : ZMod m)).symm id).det =
        ((Equiv.Perm.sign (Equiv.addRight (a : ZMod m)) : ℤ) : R) * (∏ i, c i) * ↑(z ^ a) := by
  rw [Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm,
    Finset.prod_mul_distrib]
  have hz : ∏ i : ZMod m, ↑(z ^ ((a + i.val) / m)) = (↑(z ^ a) : R) := by
    rw [← Units.coe_prod, Finset.prod_zpow_eq_zpow_sum,
      ZMod.sum_val_eq_sum_range (fun i ↦ (a + i) / (m : ℤ)),
      Int.sum_range_add_ediv a (NeZero.pos m)]
  rw [hz, mul_assoc]
