/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# The normal core of the upper-triangular subgroup of `GL`

The normal core `⋂_g g B g⁻¹` of the upper-triangular subgroup `B` of `GL_m(R)` consists of
diagonal matrices: conjugating by the permutation matrix of the transposition of `i` and `j` moves
the `(i, j)` entry to the `(j, i)` position, so a matrix all of whose conjugates are upper
triangular has no nonzero entry off the diagonal. Consequently the normal core meets the
upper-unitriangular subgroup `U` trivially, which is the hypothesis `Z ∩ U = 1` of Tits's
simplicity criterion for the standard Tits systems of the general and special linear groups.

## Main results

* `TauCeti.UpperTriangularGroup.isDiag_of_mem_normalCore`: the matrices in the normal core of the
  upper-triangular subgroup are diagonal.
* `TauCeti.UpperTriangularGroup.normalCore_inf_upperUnitriangularGroup`: the normal core of the
  upper-triangular subgroup meets the upper-unitriangular subgroup trivially.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Section 29.
-/

public section

open Matrix

namespace TauCeti.UpperTriangularGroup

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

/-- A matrix in the normal core of the upper-triangular subgroup of `GL_m(R)` is diagonal. -/
theorem isDiag_of_mem_normalCore {g : GL m R}
    (hg : g ∈ (upperTriangularGroup m R).normalCore) : (g : Matrix m m R).IsDiag := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · -- Conjugating by the transposition of `i` and `j` moves the `(i, j)` entry below the diagonal.
    have hconj : (permutationGL (k := R) (Equiv.swap i j))⁻¹ * g *
        permutationGL (k := R) (Equiv.swap i j) ∈ upperTriangularGroup m R :=
      Subgroup.normalCore_le _ <| by
        simpa using (Subgroup.normalCore_normal (upperTriangularGroup m R)).conj_mem g hg
          (permutationGL (k := R) (Equiv.swap i j))⁻¹
    simpa using (permutationGL_inv_mul_mul_permutationGL_mem_iff (Equiv.swap i j) g).mp hconj h
  · exact mem_iff.mp (Subgroup.normalCore_le _ hg) h

/-- The normal core of the upper-triangular subgroup of `GL_m(R)` meets the upper-unitriangular
subgroup trivially: a diagonal matrix with unit diagonal is the identity. -/
theorem normalCore_inf_upperUnitriangularGroup :
    (upperTriangularGroup m R).normalCore ⊓ upperUnitriangularGroup m R = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨hZ, hU⟩ := Subgroup.mem_inf.mp hg
  -- An upper-unitriangular matrix is determined by its entries above the diagonal.
  exact congrArg Subtype.val (UpperUnitriangularGroup.ext (g := ⟨g, hU⟩) (h := 1) fun i j hij ↦ by
    simpa [Matrix.one_apply_ne hij.ne] using isDiag_of_mem_normalCore hZ hij.ne)

end TauCeti.UpperTriangularGroup
