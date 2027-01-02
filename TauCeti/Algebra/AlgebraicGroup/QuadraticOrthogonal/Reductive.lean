/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Polar
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Reductivity of the special orthogonal group of a quadratic form

With two invertible, `QuadraticOrthogonal.definingHopfIdeal_eq_constantForm` identifies
the orthogonal group of a quadratic form with the constant-form group of the inverse polar
matrix. The inverse occurs because quadratic forms act on column vectors, whereas the
constant-form equation is `M C Mᵀ = C`.

The identification respects the determinant-one condition. Thus the existing subgroup
scheme `QuadraticOrthogonal.detKernelGroupScheme` is reductive for a nondegenerate form
over a field of characteristic different from two.
-/

public section

open Matrix

namespace TauCeti.QuadraticOrthogonal

/-- Over a field of characteristic different from two the special orthogonal group of
a nondegenerate quadratic form is reductive, hence smooth and geometrically connected. -/
theorem reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra
    {k : Type*} [Field k] [NeZero (2 : k)] {n : ℕ} {q : QuadraticForm k (Fin n → k)}
    (hq : q.Nondegenerate) :
    reductiveCommHopfAlgProperty k (finiteTypeDetKernelCoordinateHopfAlgebra k n q) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne _)
  let b := Pi.basisFun k (Fin n)
  let B := LinearMap.BilinForm.toMatrix b q.polarBilin
  have hs : B.IsSymm := (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr
    q.isSymm_polarBilin
  have hd : IsUnit B.det := isUnit_iff_ne_zero.mpr <|
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
      (QuadraticMap.nondegenerate_polar_iff.mpr hq)
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_eq_constantForm q (B.nonsing_inv_mul hd)]
  exact ConstantForm.reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra
    hs.inv (B.isUnit_nonsing_inv_det hd).ne_zero

end TauCeti.QuadraticOrthogonal
