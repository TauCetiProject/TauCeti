/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card

/-!
# Complete flag indices

Over a finite field of order `q`, the index of the triangular subgroup of `GLₙ` is the
product of `1 + q + ⋯ + q^i` for `i < n`. The factors count lines in the successive
quotients of a complete flag. Over a local ring, reduction gives the same index for
its Iwahori subgroup, with `q` the size of the residue field.

The comparison with the Pieri volume uses the flag factor in `New.index_borel_le`,
`New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open Matrix Finset IsLocalRing

namespace TauCeti

/-- The index of the upper-unitriangular group in the upper-triangular group is the
cardinality of the group of invertible diagonals. -/
theorem UpperTriangularGroup.relIndex_upperUnitriangularGroup {m : Type*} [Fintype m]
    [LinearOrder m] {R : Type*} [CommRing R] :
    (upperUnitriangularGroup m R).relIndex (upperTriangularGroup m R) =
      Nat.card Rˣ ^ Fintype.card m := by
  rw [Subgroup.relIndex, ← ker_diag, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr diag_surjective, Subgroup.card_top, Nat.card_fun,
    Nat.card_eq_fintype_card (α := m)]

/-- The index of the upper-triangular subgroup over a finite field of size `q` is the
product of the geometric sums `1 + q + ⋯ + q^i` for `i` less than the matrix size. -/
theorem index_upperTriangularGroup_eq_prod_geom_sum (m : Type*) [Fintype m] [LinearOrder m]
    (F : Type*) [Field F] [Finite F] :
    (upperTriangularGroup m F).index =
      ∏ i ∈ range (Fintype.card m), ∑ j ∈ range (i + 1), Nat.card F ^ j := by
  classical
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

/-- The Iwahori index over a local ring with finite residue field of size `q` is the
product of `1 + q + ⋯ + q^i` for `i` less than the matrix size. Taking the order dual
of the index type gives the same formula for lower-triangular reduction. -/
theorem index_iwahori_eq_prod_geom_sum (m : Type*) [Fintype m] [LinearOrder m]
    (R : Type*) [CommRing R] [IsLocalRing R] [Finite (ResidueField R)] :
    (iwahori m R).index =
      ∏ i ∈ range (Fintype.card m), ∑ j ∈ range (i + 1), Nat.card (ResidueField R) ^ j := by
  rw [index_iwahori, index_upperTriangularGroup_eq_prod_geom_sum]

end TauCeti
