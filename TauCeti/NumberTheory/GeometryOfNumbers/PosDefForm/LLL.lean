/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Existence
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace

/-!
# Lenstra–Lenstra–Lovász reduction of positive definite forms

Every positive definite real matrix is uniquely `Nᵀ * diagonal d * N` with `N` upper unitriangular
and `d` positive; `N` and `d` are its Cholesky coordinates. An integral change of variables makes
them bounded: a Lenstra–Lenstra–Lovász reduced basis of the lattice `ℤⁿ`, with the inner product
given by the form, has Gram–Schmidt coefficients at most `1 / 2`, and its squared residuals drop by
at most a factor `2`. These are the entries of `N` above the diagonal and the entries of `d` of the
form in that basis.

## Main results

* `TauCeti.PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul`: every form is integrally
  equivalent to one with Cholesky coordinates bounded by `1 / 2` and `2`.

## References

* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational coefficients*,
  Math. Ann. 261 (1982), 515–534.
-/

public section

open InnerProductSpace Matrix Module

namespace TauCeti.PosDefForm

variable {n : ℕ}

/-- **Every positive definite form is integrally equivalent to one with bounded Cholesky
coordinates**: `UᵀAU = Nᵀ * diagonal d * N` with `U` in `GLₙ(ℤ)`, `N` upper unitriangular with
entries at most `1 / 2` above the diagonal, and `d` positive with `dᵢ ≤ 2 dᵢ₊₁`. The columns of `U`
are a Lenstra–Lenstra–Lovász reduced basis of `ℤⁿ` for the inner product given by `A`. -/
theorem exists_actGL_eq_transpose_mul_diagonal_mul (A : PosDefForm n) :
    ∃ (U : GL (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      N.IsUpperUnitriangular ∧ (∀ i, 0 < d i) ∧ (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧
        (∀ i j, i ⋖ j → d i ≤ 2 * d j) ∧ (actGL U A).val = Nᵀ * diagonal d * N := by
  obtain ⟨v, hspan, hv⟩ := (stdBasis A).linearIndependent.exists_isLLLReduced
  have hvℤ : LinearIndependent ℤ v := hv.linearIndependent.restrict_scalars' ℤ
  let b : Basis (Fin n) ℤ (stdLattice A) := (Basis.span hvℤ).map
    (LinearEquiv.ofEq _ _ (hspan.trans (stdLattice_eq_span A).symm))
  have hb (i : Fin n) : (b i : FormSpace A) = v i := by simp [b, Basis.span_apply]
  refine ⟨(stdLatticeBasis A).toGL ((stdLatticeBasis A).equiv b (.refl _)),
    gramSchmidtCoeffs (𝕜 := ℝ) v, fun i ↦ ‖gramSchmidt ℝ v i‖ ^ 2,
    isUpperUnitriangular_gramSchmidtCoeffs hv.linearIndependent,
    norm_gramSchmidt_sq_pos hv.linearIndependent, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [← lllCoefficient_eq_gramSchmidtCoeffs]
    exact hv.abs_lllCoefficient_le hij
  · exact hv.norm_gramSchmidt_sq_le_two_mul
      (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hij))
  · simp only [coe_actGL_toGL_equiv, hb, gram_eq_conjTranspose_gramSchmidtCoeffs_mul,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id]

end TauCeti.PosDefForm
