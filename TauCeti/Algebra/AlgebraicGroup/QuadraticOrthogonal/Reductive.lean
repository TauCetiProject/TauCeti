/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Polar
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

open CategoryTheory Matrix

namespace TauCeti.QuadraticOrthogonal

variable (R : Type*) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-- The finite-type coordinate Hopf algebra of the determinant kernel of `O(q)`. -/
noncomputable def finiteTypeDetKernelCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat R :=
  FiniteTypeCommHopfAlgCat.quotient
    (⟨GeneralLinear.coordinateHopfAlgebra R n,
      inferInstanceAs (Algebra.FiniteType R (GeneralLinear.coordinateHopfAlgebra R n))⟩ :
      FiniteTypeCommHopfAlgCat R)
    (detKernelHopfIdeal R n q)

/-- The finite-type object has the determinant kernel quotient as its underlying algebra. -/
@[simp]
theorem finiteTypeDetKernelCoordinateHopfAlgebra_obj :
    (finiteTypeDetKernelCoordinateHopfAlgebra R n q).obj =
      detKernelCoordinateHopfAlgebra R n q := by
  rw [finiteTypeDetKernelCoordinateHopfAlgebra]

section Comparison

variable {R n} [Invertible (2 : R)] {C : Matrix (Fin n) (Fin n) R}

/-- The determinant-one ideals agree for the quadratic form and its inverse polar matrix. -/
theorem detKernelHopfIdeal_eq_constantForm
    (hC : C * LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin n)) q.polarBilin = 1) :
    detKernelHopfIdeal R n q = ConstantForm.detKernelHopfIdeal R n C := by
  rw [detKernelHopfIdeal_def, definingHopfIdeal_eq_constantForm q hC,
    ConstantForm.detKernelHopfIdeal_def]

/-- Equality as closed subgroups of the same general linear group. -/
theorem detKernelGroupScheme_eq_constantForm
    (hC : C * LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin n)) q.polarBilin = 1) :
    detKernelGroupScheme R n q = ConstantForm.detKernelGroupScheme R n C := by
  rw [detKernelGroupScheme, ConstantForm.detKernelGroupScheme,
    detKernelHopfIdeal_eq_constantForm q hC]

/-- The inverse polar matrix comparison on finite-type coordinate Hopf algebras. -/
theorem finiteTypeDetKernelCoordinateHopfAlgebra_eq_constantForm
    (hC : C * LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin n)) q.polarBilin = 1) :
    finiteTypeDetKernelCoordinateHopfAlgebra R n q =
      ConstantForm.finiteTypeDetKernelCoordinateHopfAlgebra R n C := by
  apply ObjectProperty.FullSubcategory.ext
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj,
    ConstantForm.finiteTypeDetKernelCoordinateHopfAlgebra_obj, detKernelCoordinateHopfAlgebra,
    ConstantForm.detKernelCoordinateHopfAlgebra, detKernelHopfIdeal_eq_constantForm q hC]

end Comparison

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
