/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Normalizer of the upper-unitriangular group

Over any commutative ring, conjugating upper transvections detects whether a matrix
normalizes the upper-unitriangular group.
-/

public section

open Matrix

namespace TauCeti

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- The normalizer of the upper-unitriangular group is the upper-triangular group. -/
theorem normalizer_upperUnitriangularGroup (R : Type*) [CommRing R] :
    Subgroup.normalizer (upperUnitriangularGroup ι R : Set (GL ι R)) =
      upperTriangularGroup ι R := by
  refine le_antisymm ?_ (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup ι R)
  intro g hg
  apply UpperTriangularGroup.mem_iff.mpr
  intro i
  -- Descend through the rows. For j < i compare the (i,i) entries of g(1 + Eⱼᵢ) and ug.
  refine wellFounded_gt.induction (C := fun i ↦ ∀ ⦃j : ι⦄, j < i → g.val i j = 0) i ?_
  intro i ih j hji
  let t := transvectionUnit hji.ne (1 : R)
  let u := g * t * g⁻¹
  have hu := UpperUnitriangularGroup.mem_iff.mp ((Subgroup.mem_normalizer_iff.mp hg t).mp
    (transvectionUnit_mem_upperUnitriangularGroup hji 1))
  have hdiag : (u.val * g.val) i i = g.val i i :=
    hu.mul_apply_of_forall_lt_eq_zero g.val (fun k h ↦ ih k h h)
  have he : u * g = g * t := inv_mul_cancel_right _ _
  rw [← Units.val_mul, he, Units.val_mul] at hdiag
  simpa only [t, coe_transvectionUnit, Matrix.mul_transvection_apply_same, one_mul,
    add_eq_left] using hdiag

end TauCeti
