/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-!
# The determinant after replacing a basis vector

If two bases agree away from one index, replacing the vector at that index by the
same vector gives equal determinants. The pointwise form of
`Module.Basis.det_smul_mk_coord_eq_det_update` then compares the two coordinates.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- Cramer's rule in a background basis `b`. Replacing the `i`-th vector of `a` by `x`
multiplies the determinant by the `i`-th coordinate of `x` in `a`. -/
theorem det_mul_coord_eq_det_update (b a : Basis ι R M) (i : ι) (x : M) :
    b.det a * a.coord i x = b.det (Function.update a i x) := by
  have ha : Basis.mk a.linearIndependent a.span_eq.ge = a := by
    ext j
    rw [Basis.mk_apply]
  have h := b.det_smul_mk_coord_eq_det_update a.linearIndependent a.span_eq.ge i
  rw [ha] at h
  exact DFunLike.congr_fun h x

end Module.Basis
