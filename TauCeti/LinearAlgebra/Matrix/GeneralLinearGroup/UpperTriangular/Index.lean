/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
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

/-- The index of the upper-triangular subgroup over a finite field of size `q` is the
product of the geometric sums `1 + q + ⋯ + q^i` for `i` less than the matrix size. -/
theorem index_upperTriangularGroup_eq_prod_geom_sum (m : Type*) [Fintype m] [LinearOrder m]
    (F : Type*) [Field F] [Finite F] :
    (upperTriangularGroup m F).index =
      ∏ i ∈ range (Fintype.card m), ∑ j ∈ range (i + 1), Nat.card F ^ j := by
  classical
  set q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let e := Fintype.orderIsoFinOfCardEq m rfl
  -- Reindex the known unitriangular index from `Fin` to the given ordered coordinates.
  have hU : (upperUnitriangularGroup m F).index =
      ∏ i ∈ range (Fintype.card m), (q ^ (i + 1) - 1) := by
    rw [← index_upperUnitriangularGroup, Subgroup.index_eq_card_div, Subgroup.index_eq_card_div,
      Nat.card_congr (GeneralLinearGroup.reindex (R := F) e.toEquiv).toEquiv,
      Nat.card_congr (e.reindexUpperUnitriangularGroup F).toEquiv]
  have hdiag : (upperUnitriangularGroup m F).relIndex (upperTriangularGroup m F) =
      (q - 1) ^ Fintype.card m := by
    rw [Subgroup.relIndex, ← UpperTriangularGroup.ker_diag, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr UpperTriangularGroup.diag_surjective, Subgroup.card_top,
      Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card (α := m)]
  have h := Subgroup.relIndex_mul_index
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup (m := m) (R := F))
  rw [hdiag, hU] at h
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
