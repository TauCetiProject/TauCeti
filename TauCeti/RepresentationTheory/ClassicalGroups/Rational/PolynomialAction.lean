/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Action
import TauCeti.RingTheory.MvPolynomial.Finrank
-- Non-public: the `Fintype` instance `Finsupp.fintypeDegreeEq` is used only inside a proof.
import TauCeti.Data.Finsupp.Weight

/-!
# Polynomial substitution representations

An action on homogeneous forms by substitution is polynomial if its substitution matrix
is given by polynomials in the entries of the acting general linear group. The coefficient
polynomials are obtained by substitution over the polynomial coefficient ring, before
specializing those entries to a group element.

In particular each factor of `GL_m(ℂ) × GL_n(ℂ)` acts polynomially on the homogeneous forms on
`m × n` matrices under the substitution `P(Z) ↦ P(gᵀ * Z * h)`.
-/

public section

open Matrix MvPolynomial TauCeti.Matrix.GeneralLinearGroup
open scoped Kronecker

namespace TauCeti

/-- An action by substitution in a matrix whose entries are polynomials in `g` is polynomial.
The matrix `A` packages those entry polynomials before evaluation at `g`. -/
theorem isPolynomialRep_of_polynomialAction {n d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Representation ℂ (GL (Fin n) ℂ) (homogeneousSubmodule ι ℂ d)}
    (A : Matrix ι ι (MvPolynomial (Fin n × Fin n) ℂ))
    (hρ : ∀ (g : GL (Fin n) ℂ) (p : homogeneousSubmodule ι ℂ d),
      (ρ g p : MvPolynomial ι ℂ) = polynomialAction
        (A.map (eval fun ij ↦ (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)) p) :
    IsPolynomialRep ρ := by
  classical
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (homogeneousMonomialBasis (R := ℂ) d)).mpr fun i j ↦ ?_
  refine mem_polynomialFunctions.mpr ⟨(polynomialAction A (monomial j.val 1)).coeff i.val,
    fun g ↦ ?_⟩
  let e := eval (fun ij : Fin n × Fin n ↦ (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)
  have he : map e (polynomialAction A (monomial j.val 1)) =
      polynomialAction (A.map e) (monomial j.val 1) := by
    simp only [polynomialAction_eq_linearSubst_transpose, map_linearSubst, transpose_map,
      map_monomial, map_one]
  rw [LinearMap.toMatrix_apply, homogeneousMonomialBasis_repr_apply, hρ,
    coe_homogeneousMonomialBasis]
  exact (congrArg (fun p : MvPolynomial ι ℂ ↦ p.coeff i.val) he).symm.trans
    (coeff_map e _ _)

/-- The left factor acts polynomially on the degree-`d` forms on rectangular matrices. -/
theorem isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inl (m n d : ℕ) :
    IsPolynomialRep ((rectangularHomogeneousMatrixRep d).comp
      (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  apply isPolynomialRep_of_polynomialAction (mvPolynomialX (Fin m) (Fin m) ℂ ⊗ₖ 1)
  intro g p
  rw [MonoidHom.comp_apply, MonoidHom.inl_apply, coe_rectangularHomogeneousMatrixRep_apply]
  congr 2
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : j = l <;> simp [h]

/-- The right factor acts polynomially on the degree-`d` forms on rectangular matrices. -/
theorem isPolynomialRep_rectangularHomogeneousMatrixRep_comp_inr (m n d : ℕ) :
    IsPolynomialRep ((rectangularHomogeneousMatrixRep d).comp
      (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  apply isPolynomialRep_of_polynomialAction (1 ⊗ₖ mvPolynomialX (Fin n) (Fin n) ℂ)
  intro g p
  rw [MonoidHom.comp_apply, MonoidHom.inr_apply, coe_rectangularHomogeneousMatrixRep_apply]
  congr 2
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> simp [h]

end TauCeti
