/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Opposite

/-!
# Opposite transvections in the special linear group

`Matrix.SpecialLinearGroup.transvection_mul_transvection_eq_mul_diag2nUnit_mul` factors the
product of two opposite transvections over a commutative ring when the pivot is a unit.
The proof applies the Tau Ceti contributors' `TauCeti.transvectionUnit_mul_opposite` for GL,
which uses `Matrix.transvection_mul_transvection_eq_mul_diagonal_mul` by the Tau Ceti contributors
and Richard Eager.

This gives the matrix relation of B. Conrad, *Reductive group schemes*, Panoramas et
Synthèses 42–43, SMF, 2014, Theorem 4.2.6, formula (4.2.1), on the chosen two coordinates.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The relation between opposite transvections: if `c = 1 + ab` is a unit, then
`x_ij(a) x_ji(b) = x_ji(b / c) d_ij(c) x_ij(a / c)`, where `d_ij(c) = diag2nUnit hij c` has diagonal
entries `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
theorem transvection_mul_transvection_eq_mul_diag2nUnit_mul {A : Type*} [CommRing A]
    {m : Type*} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) :
    transvection hij a * transvection hij.symm b =
      transvection hij.symm (↑c⁻¹ * b) * diag2nUnit hij c * transvection hij (↑c⁻¹ * a) := by
  apply toGL_injective
  simp only [map_mul, TauCeti.toGL_transvection_eq_transvectionUnit, toGL_diag2nUnit]
  exact TauCeti.transvectionUnit_mul_opposite hij a b c hc _
    (by simp) (by simp [hij.symm]) fun k hi hj ↦ by simp [hi, hj]

end Matrix.SpecialLinearGroup
