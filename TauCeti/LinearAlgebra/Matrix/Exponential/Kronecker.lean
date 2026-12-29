/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.TensorProduct
public import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic


/-!
# Finite logarithms and exponentials of Kronecker products

Over a commutative ℚ-algebra the logarithm of a Kronecker product of unipotent matrices
is the sum of the logarithms acting on their respective factors. The exponential of the
corresponding sum of nilpotents is the Kronecker product of their exponentials.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Kronecker in
/-- The logarithm of a Kronecker product of unipotent matrices is the sum of the two
logarithms acting on the respective tensor factors. -/
theorem nilpotentLog_kronecker {m A : Type*} [Fintype m] [DecidableEq m]
    [CommRing A] [Algebra ℚ A]
    {X : Matrix n n A} {Y : Matrix m m A} (hX : IsNilpotent (X - 1)) (hY : IsNilpotent (Y - 1)) :
    IsNilpotent.log (X ⊗ₖ Y) = IsNilpotent.log X ⊗ₖ 1 + 1 ⊗ₖ IsNilpotent.log Y := by
  let L := kroneckerOneAlgHom A m (α := A) (m := n)
  let R := oneKroneckerAlgHom A m (α := A) (m := n)
  have h₁ : IsNilpotent (L X - 1) := by
    rw [← map_one L, ← map_sub]
    exact hX.map L
  have h₂ : IsNilpotent (R Y - 1) := by
    rw [← map_one R, ← map_sub]
    exact hY.map R
  have hc : Commute (L X) (R Y) := by
    simpa [L, R] using commute_kronecker_one_one_kronecker X Y
  have hmul : L X * R Y = X ⊗ₖ Y := by
    simpa [L, R] using (kronecker_eq_kronecker_one_mul_one_kronecker X Y).symm
  rw [← hmul, IsNilpotent.log_mul_of_commute hc h₁ h₂, ← IsNilpotent.map_log hX L,
    ← IsNilpotent.map_log hY R]
  simp [L, R]

open scoped Kronecker in
/-- The exponential of a Kronecker sum of nilpotents is a Kronecker product. -/
theorem nilpotentExp_kronecker_one_add_one_kronecker {m A : Type*} [Fintype m] [DecidableEq m]
    [CommRing A] [Module ℚ A] {X : Matrix n n A} {Y : Matrix m m A}
    (hX : IsNilpotent X) (hY : IsNilpotent Y) :
    IsNilpotent.exp (X ⊗ₖ 1 + 1 ⊗ₖ Y) = IsNilpotent.exp X ⊗ₖ IsNilpotent.exp Y := by
  let L := kroneckerOneAlgHom A m (α := A) (m := n)
  let R := oneKroneckerAlgHom A m (α := A) (m := n)
  have hc : Commute (L X) (R Y) := by
    simpa [L, R] using commute_kronecker_one_one_kronecker X Y
  have hmul : L (IsNilpotent.exp X) * R (IsNilpotent.exp Y) =
      IsNilpotent.exp X ⊗ₖ IsNilpotent.exp Y := by
    simpa [L, R] using (kronecker_eq_kronecker_one_mul_one_kronecker
      (IsNilpotent.exp X) (IsNilpotent.exp Y)).symm
  rw [← hmul, IsNilpotent.map_exp hX L, IsNilpotent.map_exp hY R,
    ← IsNilpotent.exp_add_of_commute hc (hX.map L) (hY.map R)]
  simp [L, R]

end Matrix
