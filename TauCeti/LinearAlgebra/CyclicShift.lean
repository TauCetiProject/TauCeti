/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.BigOperators.ZPow
import Mathlib.Tactic.LinearCombination
public import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Algebra.Order.Floor.BigOperators
public import Mathlib.LinearAlgebra.Determinant

/-!
# Iteration and determinant of a cyclic difference operator

For a reduced slope `a/m`, multiplication by a local parameter `z` shifts monomial indices
by `m`, while the difference operator shifts them by `a`. In a basis indexed by residues
the arrow from `i` carries a factor `z^⌊(a+i)/m⌋` and a constant `c i`.

* `LinearMap.iterate_eq_of_cyclicShift` computes a full turn on the indexed vectors when
  `F(z x) = p z F(x)`. The power of `p` includes the shift `(a-1)(m-1)/2`.
* `Matrix.det_diagonal_submatrix_addRight` computes the determinant of the coefficient
  matrix. Both invariants depend on the constants only through their product.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac.
  Sci. Toulouse **16** (2007), §2, for restriction of scalars of pure modules.
-/

public section

open Finset

variable {m : ℕ} [NeZero m] {a : ℤ}

/-- For step `a` coprime to `m`, the weighted cyclic shift has determinant
`(-1)^(m-1) (∏ i, c i) z^a`, including for negative steps. -/
theorem Matrix.det_diagonal_submatrix_addRight {R : Type*} [CommRing R] (ha : IsUnit (a : ZMod m))
    (z : Rˣ) (c : ZMod m → R) :
    ((Matrix.diagonal (fun i : ZMod m ↦ c i * ↑(z ^ ((a + i.val) / m)))).submatrix
      (Equiv.addRight (a : ZMod m)).symm id).det =
        (-1 : R) ^ (m - 1) * (∏ i, c i) * ↑(z ^ a) := by
  rw [Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm,
    ZMod.sign_addRight_of_isUnit ha, Finset.prod_mul_distrib]
  have hz : ∏ i : ZMod m, ↑(z ^ ((a + i.val) / m)) = (↑(z ^ a) : R) := by
    change ∏ i : ZMod m, (Units.coeHom R) (z ^ ((a + i.val) / m)) = _
    rw [← map_prod, Finset.prod_zpow_eq_zpow_sum,
      ZMod.sum_val_eq_sum_range (fun i ↦ (a + i) / (m : ℤ)),
      Int.sum_range_add_ediv a (NeZero.pos m)]
    rfl
  rw [hz, mul_assoc]
  simp

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- When `F` increases a monomial index by `a`, the product of the arrow coefficients
over a full period is the product of the residue weights times the indicated power of `p`. -/
theorem LinearMap.iterate_eq_of_shift_ediv (ha : IsUnit (a : ZMod m)) (p : Rˣ) (c : ZMod m → R)
    (F : M →ₗ[R] M) (u : ℤ → M)
    (h : ∀ s : ℤ, F (u s) = (↑(p ^ (s / m)) * c s) • u (s + a)) (s : ℤ) :
    F^[m] (u s) = (↑(p ^ (s + (a - 1) * (m - 1 : ℤ) / 2)) * ∏ i, c i) • u (s + m * a) := by
  have hi (n : ℕ) : F^[n] (u s) =
      (↑(p ^ ∑ i ∈ Finset.range n, (s + i * a) / (m : ℤ)) *
        ∏ i ∈ Finset.range n, c (s + i * a)) • u (s + n * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, h, smul_smul, sum_range_succ,
        prod_range_succ, zpow_add, Units.val_mul, mul_mul_mul_comm]
      simp [add_mul, add_assoc]
  rw [hi, Int.sum_range_add_mul_ediv ha]
  have hc : ∏ i ∈ Finset.range m, c (s + i * a) = ∏ i, c i := by
    rw [← ZMod.prod_val_eq_prod_range (n := m) (fun i ↦ c (s + i * a))]
    simpa using Equiv.prod_comp (ha.unit.mulRight.trans (Equiv.addLeft (s : ZMod m))) c
  rw [hc]

variable {S : Type*} [Monoid S] [MulAction S M] [SMulCommClass R S M]

/-- After one turn the cyclic operator acts on the vector indexed by `j` by the parameter
power `z^a`, the product of the constants and `p^(j + (a-1)(m-1)/2)`. The vectors need
not be linearly independent. -/
theorem LinearMap.iterate_eq_of_cyclicShift (ha : IsUnit (a : ZMod m)) (p : Rˣ) (z : Sˣ)
    (c : ZMod m → R)
    (F : M →ₗ[R] M) (e : ZMod m → M)
    (hz : ∀ x : M, F (z • x) = p • z • F x)
    (h : ∀ i, F (e i) = c i • (z ^ ((a + i.val) / m) : Sˣ) • e (i + a)) (j : ZMod m) :
    F^[m] (e j) = (↑(p ^ ((j.val : ℤ) + (a - 1) * (m - 1 : ℤ) / 2)) * ∏ i, c i) •
      (z ^ a : Sˣ) • e j := by
  have hzpow (k : ℤ) (x : M) : F ((z ^ k : Sˣ) • x) = (p ^ k : Rˣ) • (z ^ k : Sˣ) • F x := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, mul_smul, hz, ih,
        zpow_add, zpow_one, mul_smul, ← smul_comm (p ^ _) z, mul_smul]
    | pred k ih =>
      apply (MulAction.injective z)
      apply (MulAction.injective p)
      dsimp only
      rw [← hz, ← smul_comm (p ^ _) z, ← mul_smul, ← mul_smul, ← mul_smul]
      simp only [← zpow_one_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by omega, ih]
  let u (s : ℤ) := (z ^ (s / m) : Sˣ) • e s
  have hu (s : ℤ) : F (u s) = (↑(p ^ (s / m)) * c s) • u (s + a) := by
    have hd : (s + a) / (m : ℤ) = s / m + (a + (s : ZMod m).val) / m := by
      rw [ZMod.val_intCast, add_comm (s / _),
        ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]
      congr 1
      linear_combination -(Int.emod_add_mul_ediv s (m : ℤ))
    dsimp only [u]
    rw [hzpow, h, hd, zpow_add, mul_smul, mul_smul, Int.cast_add]
    simp only [Units.smul_def, smul_comm (c _)]
  have hj : (j.val : ℤ) / m = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.val_lt)
  have huj : u j.val = e j := by
    dsimp only [u]
    rw [hj, zpow_zero, one_smul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have huj' : u (j.val + m * a) = (z ^ a : Sˣ) • e j := by
    dsimp only [u]
    rw [Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)), hj, zero_add]
    simp
  rw [← huj, LinearMap.iterate_eq_of_shift_ediv ha p c F u hu, huj', huj]
