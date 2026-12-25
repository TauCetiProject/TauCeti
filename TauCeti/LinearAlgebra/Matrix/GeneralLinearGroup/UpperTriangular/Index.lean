/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card

/-!
# Complete flag indices

Over a finite field of order `q`, the index of the triangular subgroup of `GLₙ` is the
q-factorial `[n]_q!`, the product of `1 + q + ⋯ + q^i` for `i < n`. The factors count
lines in the successive quotients of a complete flag. The relative index of the
unitriangular subgroup is computed first, using the diagonal projection.

The order of `GLₙ` over the same field is `q ^ (n choose 2) * (q - 1) ^ n * [n]_q!`
(`TauCeti.natCard_GL_eq_mul_qFactorial`): there are `[n]_q!` complete flags, and each is the flag of
`q ^ (n choose 2) * (q - 1) ^ n` ordered bases.

The comparison with the Pieri volume uses the flag factor in `New.index_borel_le`,
`New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open Matrix Finset

namespace TauCeti

/-- The index of the upper-unitriangular group in the upper-triangular group is the
cardinality of the group of invertible diagonals. -/
theorem UpperTriangularGroup.relIndex_upperUnitriangularGroup
    {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R] :
    (upperUnitriangularGroup m R).relIndex (upperTriangularGroup m R) =
      Nat.card Rˣ ^ Fintype.card m := by
  rw [Subgroup.relIndex, ← ker_diag, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr diag_surjective, Subgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := m)]

/-- The index of the upper-triangular subgroup over a finite field of size `q` is the
q-factorial of the matrix size, counting complete flags. -/
theorem index_upperTriangularGroup_eq_qFactorial (m : Type*) [Fintype m] [LinearOrder m]
    (F : Type*) [Field F] [Finite F] :
    (upperTriangularGroup m F).index = qFactorial (Nat.card F) (Fintype.card m) := by
  classical
  rw [qFactorial_def]
  set q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have h := Subgroup.relIndex_mul_index
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup (m := m) (R := F))
  rw [UpperTriangularGroup.relIndex_upperUnitriangularGroup, Nat.card_units,
    index_upperUnitriangularGroup] at h
  have hprod : (∏ _i ∈ range (Fintype.card m), (q - 1)) = (q - 1) ^ Fintype.card m := by
    rw [prod_const, card_range]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.sub_pos_of_lt hq) _)
  rw [h, ← hprod, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by
    rw [mul_comm, geom_sum_mul_of_one_le hq.le]

/-- **The order of the general linear group and complete flags.** For a finite index type `m` with
`n` elements and a field with `q` elements, `|GL m F| = q ^ (n choose 2) * (q - 1) ^ n * [n]_q!`:
the number of bases adapted to one complete flag times the number of complete flags. For an infinite
field both sides are `1` when `m` is empty and `0` otherwise. -/
theorem natCard_GL_eq_mul_qFactorial (m : Type*) [Fintype m] [DecidableEq m] (F : Type*) [Field F] :
    Nat.card (GL m F) = Nat.card F ^ (Fintype.card m).choose 2 *
      (Nat.card F - 1) ^ Fintype.card m * qFactorial (Nat.card F) (Fintype.card m) := by
  have hgeom (i : ℕ) : Nat.card F ^ (i + 1) - 1 =
      (Nat.card F - 1) * ∑ j ∈ range (i + 1), Nat.card F ^ j := by
    rcases Nat.eq_zero_or_pos (Nat.card F) with h | h
    · simp [h]
    · rw [mul_comm, geom_sum_mul_of_one_le h]
  rw [natCard_GL, qFactorial_def, prod_congr rfl fun i _ ↦ hgeom i, prod_mul_distrib, prod_const,
    card_range, mul_assoc]

end TauCeti
