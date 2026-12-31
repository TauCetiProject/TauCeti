/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Orientation
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Integral volume forms and orientations

An integral volume equivalence computes determinants in every basis with its induced
orientation, since the only positive unit of the integers is one.
-/

public section

open Module

namespace LinearEquiv

open exteriorPower

/-- In a positively oriented integral basis, a volume equivalence evaluates a wedge as
the determinant of its vectors in that basis. -/
theorem apply_ιMulti_eq_det_of_orientation_eq {M : Type*} [AddCommGroup M] [Module ℤ M]
    {n : ℕ} (vol : ⋀[ℤ]^n M ≃ₗ[ℤ] ℤ) {e : Basis (Fin n) ℤ M}
    (he : e.orientation = volOrientation vol) (v : Fin n → M) :
    vol (ιMulti ℤ n v) = e.det v := by
  let f := alternatingMapLinearEquiv.symm vol.toLinearMap
  have hf (w : Fin n → M) : f w = vol (ιMulti ℤ n w) :=
    alternatingMapLinearEquiv_symm_apply _ _
  have hu : IsUnit (f e) := by
    rw [hf]
    exact e.isUnit_apply_ιMulti vol
  have hray : SameRay ℤ e.det f := (ray_eq_iff _ _).mp he
  have hpos : 0 < f e := by
    rwa [f.eq_smul_basis_det e, sameRay_smul_right_iff_of_ne e.det_ne_zero hu.ne_zero] at hray
  have hone : f e = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  rw [← hf]
  have hdet : f = e.det := by simpa only [hone, one_smul] using f.eq_smul_basis_det e
  rw [hdet]

end LinearEquiv
