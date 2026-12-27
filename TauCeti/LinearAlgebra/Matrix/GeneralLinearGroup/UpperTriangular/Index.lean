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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card

/-!
# The order of the triangular subgroup and complete flag indices

Over a finite field of order `q`, the index of the triangular subgroup of `GLₙ` is the
q-factorial `[n]_q!`, the product of `1 + q + ⋯ + q^i` for `i < n`. The factors count
lines in the successive quotients of a complete flag. The relative index of the
unitriangular subgroup is computed first, using the diagonal projection; it also gives the order
`|R| ^ (n.choose 2) * |Rˣ| ^ n` of the triangular subgroup over any commutative ring `R`.
The kernel of the diagonal projection has `|R| ^ (n.choose 2)` elements
(`TauCeti.UpperTriangularGroup.natCard_ker_diag`).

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

/-- The order of the kernel of the diagonal projection of the upper-triangular group over a
commutative ring `R`: an element of the kernel is determined by its `(Fintype.card m).choose 2`
entries strictly above the diagonal. Over an infinite ring `R` both sides equal `1` in size at most
one and `0` in larger sizes. -/
theorem UpperTriangularGroup.natCard_ker_diag
    {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R] :
    Nat.card (UpperTriangularGroup.diag (m := m) (R := R)).ker =
      Nat.card R ^ (Fintype.card m).choose 2 := by
  rw [ker_diag, ← natCard_upperUnitriangularGroup]
  exact Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe upperUnitriangularGroup_le_upperTriangularGroup).toEquiv

/-- **The order of the upper-triangular group** over a commutative ring `R`, in size `n`: the
entries above the diagonal are arbitrary and the diagonal entries are units, so it is
`|R| ^ (n.choose 2) * |Rˣ| ^ n`. Over an infinite ring `Nat.card R = 0`. -/
theorem natCard_upperTriangularGroup (m : Type*) [Fintype m] [LinearOrder m] (R : Type*)
    [CommRing R] :
    Nat.card (upperTriangularGroup m R) =
      Nat.card R ^ (Fintype.card m).choose 2 * Nat.card Rˣ ^ Fintype.card m := by
  rw [← Subgroup.relIndex_mul_card (upperUnitriangularGroup m R),
    inf_of_le_left UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup,
    UpperTriangularGroup.relIndex_upperUnitriangularGroup, natCard_upperUnitriangularGroup,
    mul_comm]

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

end TauCeti
