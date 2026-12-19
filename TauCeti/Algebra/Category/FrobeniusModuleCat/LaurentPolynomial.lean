/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing
public import TauCeti.Algebra.Polynomial.Laurent.Units
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Linearized Frobenius modules over principal ideal domains and Laurent polynomials

Finite projective carriers over a principal ideal domain are free. For Laurent polynomial
coefficients the determinant of a system matrix is a unit monomial.
-/

public section

open scoped LaurentPolynomial Matrix

namespace TauCeti.FrobeniusModuleCat

/-- A finite projective linearized Frobenius module over a PID has a free carrier. -/
theorem free_of_isFiniteProjective {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {σ : R →+* R} (N : (isFiniteProjective σ).FullSubcategory) :
    Module.Free R N.obj.carrier := by
  have : Module.Finite R N.obj.carrier := (isFiniteProjective_iff.mp N.property).1
  have : Module.Projective R N.obj.carrier := (isFiniteProjective_iff.mp N.property).2
  exact Module.free_of_finite_type_torsion_free'

variable {𝕜 : Type*}

/-- Every system matrix of a difference module over `𝕜[T;T⁻¹]` in a finite basis has
determinant of the form `c * T^d` with `c ∈ 𝕜ˣ` and `d : ℤ`. -/
theorem exists_det_systemMatrix_eq_C_mul_T [Field 𝕜] {σ : 𝕜[T;T⁻¹] →+* 𝕜[T;T⁻¹]} {n : ℕ}
    (N : FrobeniusModuleCat σ) (b : Module.Basis (Fin n) 𝕜[T;T⁻¹] N.carrier) :
    ∃ (c : 𝕜ˣ) (d : ℤ),
      (N.systemMatrix b).val.det = LaurentPolynomial.C (c : 𝕜) * LaurentPolynomial.T d := by
  have hu := (Matrix.GeneralLinearGroup.det (N.systemMatrix b)).isUnit
  obtain ⟨c, hc, d, hd⟩ := LaurentPolynomial.isUnit_iff.mp hu
  exact ⟨hc.unit, d, hd.symm⟩

end TauCeti.FrobeniusModuleCat
