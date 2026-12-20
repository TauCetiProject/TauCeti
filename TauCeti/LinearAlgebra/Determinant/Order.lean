/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# Positive determinants under composition and inversion

Endomorphisms with positive determinants have a composite with positive determinant, and a
linear equivalence with positive determinant has an inverse with positive determinant.
These statements hold for arbitrary modules over a preordered commutative ring, with the
corresponding monotonicity or order reflection property of multiplication. They need no finite
basis hypothesis, as the native determinant multiplication laws hold without one.
-/

public section

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [Preorder R] [AddCommGroup M] [Module R M]

namespace LinearMap

/-- The composite of two endomorphisms with positive determinants has positive determinant. -/
theorem det_comp_pos [PosMulStrictMono R] (f g : M →ₗ[R] M)
    (hf : 0 < f.det) (hg : 0 < g.det) : 0 < (f.comp g).det := by
  rw [det_comp]
  exact mul_pos hf hg

end LinearMap

namespace LinearEquiv

/-- The inverse of a linear equivalence with positive determinant has positive determinant. -/
theorem det_coe_symm_pos [PosMulReflectLT R] (f : M ≃ₗ[R] M)
    (hf : 0 < (f : M →ₗ[R] M).det) : 0 < (f.symm : M →ₗ[R] M).det := by
  have h1 : (0 : R) < 1 :=
    pos_of_mul_pos_right (by simpa only [mul_one] using hf) hf.le
  exact pos_of_mul_pos_right (f.det_mul_det_symm.symm ▸ h1) hf.le

end LinearEquiv
